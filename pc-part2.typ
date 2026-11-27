#import "lib/template.typ": template

#show: template.with(
  titleString: "Parallel Computing, Part 2",
  author: "Giacomo Ellero",
  date: "A.Y. 2026/2027",
  toc: false,
  nameInFooter: false,
  bigHeading: false,
  margin: (x: 20mm, y: 22mm),
)

#set document(title: "Parallel Computing, Part 2", author: "Giacomo Ellero")
#set par(justify: false, spacing: 0.9em)
#show raw: set text(size: 12pt)
#set math.equation(numbering: none)

_From the PRAM model in `pc.typ` to real programs: find what can run together, express it correctly,
then check whether it actually runs faster._

#outline(title: [Topics], depth: 1)

= Designing parallel algorithms

*Concurrency* means tasks can make progress independently; *parallelism* means they actually run at
the same time. A task graph describes the first. Hardware and scheduling determine the second.

Parallelism shows up at different levels. A word-level `&` handles many *bits* at once; pipelined or
superscalar hardware overlaps *instructions*; independent loop iterations or pipeline stages
processing different items give us parallel *work* to distribute. In a pipeline, one item still
visits stages in order; it's the throughput of many items that improves.

*Why doesn't the compiler do it all?* It must prove that reordering is safe. Two loops writing
bitwise AND and OR results might look independent, but their pointer arguments can overlap with each
other or with the input arrays. A valid C `restrict` contract can help the compiler rule out
aliasing. A pragma is not a way to make a real dependency disappear.

== PCAM design method

+ *Partitioning:* expose many small tasks before committing to a machine. Domain decomposition
  divides the data (e.g., grid tiles); functional decomposition divides the work (e.g., stages of an
  audio filter). Aim for more tasks than workers, comparable costs, and a task count that grows with
  input size.
+ *Communication:* record who produces what and who needs it. Is the traffic local or global,
  regular or irregular, known in advance or dynamic? Use point-to-point transfers for pairs and
  collective operations for groups. On real hardware, transmission and synchronization both cost
  time; overlap transfers with independent computation where possible.
+ *Agglomeration:* group small tasks to amortize scheduling and communication. Bigger grid tiles do
  more work per boundary value exchanged, but too few tiles leave workers idle. A little duplication
  can be cheaper than communicating, as long as it doesn't blow up storage or work.
+ *Mapping:* assign tasks to resources. Put independent tasks on different workers, but keep heavily
  communicating tasks close. Use static assignment for predictable work and dynamic scheduling when
  the balance is worth the overhead. Revisit earlier choices if these goals conflict.

*Pick the model to match the machine.* Pthreads gives explicit threads and locks; OpenMP gives
directives for a shared-memory team. MPI uses explicit messages between processes; MPI across nodes
plus OpenMP within each node is a common combination. CUDA and OpenCL target data-parallel kernels;
Verilog/VHDL describe hardware, while Spark targets distributed data processing. Halide separates
what an image computation does from its schedule (tiling, vectorization, parallelism).

== Work, span, and a fair baseline

Draw a DAG: nodes are tasks with costs, edges are precedence constraints. *Work* $W$ is the sum of
all costs; *span* $S$ is the longest weighted path. For stages in sequence, add spans; for
independent branches joined at the end, take their maximum. Work adds in both cases.

$
  T_p >= max(W/p, S), quad "average parallelism" = W/S.
$

$W/S$ is the average number of busy processors in an ideal execution that finishes in time $S$, not
the peak number needed. Don't maximize that ratio by doing extra work. Check both $W$ and $S$.

*Exercise example.* In $((A A) B - C D^top) + (E^2 D^2)$, treat each matrix product as a single task
of cost 64 and each add or subtract as cost 16; ignore transpose cost. Start $A A$, $C D^top$, $E^2$
and $D^2$ together. The left chain through $(A A) B$, subtraction and final addition costs
$64 + 64 + 16 + 16 = 160$. Total work is $6 dot 64 + 2 dot 16 = 416$, so $W/S = 2.6$.

*Fibonacci warning:* parallelizing the two branches of naïve recursion still leaves exponential
total work. The iterative algorithm takes linear time. Compare against a good sequential algorithm,
not just the parallel version with one worker.

= Dependences and control patterns

== What actually has to stay in order?

For statements $i$ then $j$ in the serial program, $R$ is the set of locations read and $W$ the set
written. The order matters whenever one of these intersections is nonempty:

- *RAW (true dependence),* $W_i inter R_j$: the consumer needs the value the producer writes.
- *WAR (anti-dependence),* $R_i inter W_j$: the reader needs the old value before it is overwritten.
- *WAW (output dependence),* $W_i inter W_j$: the final value depends on which write is last.

Two reads of the same location don't conflict. WAR and WAW can sometimes be removed by giving
different values different storage (renaming or privatization). For RAW, preserve the edge or change
the algorithm. A dependence is an ordering requirement; a *data race* is what you get when
conflicting accesses from different threads, at least one a write, aren't properly ordered or
protected.

*Loop trick:* write out a few iterations and look at the indices. Edges inside one iteration do not
stop you distributing whole iterations. Edges between iterations are *loop-carried*.

- `a[i] = f(a[i-1])`: one RAW chain. A plain parallel loop is wrong.
- `a[i+10] = f(a[i])`: ten independent chains, one per residue class modulo ten. Parallelize across
  chains, not within them.
- `a[i][j] = f(a[i][j-1])`: independent rows, sequential within a row. Prefer assigning whole rows
  when possible rather than syncing after every column.

== Building blocks

Serial control: sequence, selection, iteration, recursion. *Nesting* lets us combine those with
parallel patterns. *Fork–join* starts concurrent branches and waits for them before the
continuation. *Divide and conquer* uses this recursively on independent subproblems; switch to
serial work below a cutoff so tiny tasks don't swamp the runtime.

*Map:* apply the same operation independently to every item, e.g., SAXPY: `y[i] = a*x[i] + y[i]`. It
can read one or several input arrays; iterations can run in any order if they don't interfere. A
*stencil* also reads a neighborhood (common in PDEs and imaging); separate old and new grids if
neighbors need the old values. A *workpile* lets work items enqueue new work; finish only when no
work is queued or still being processed.

*Fuse maps* when the intermediate array serves only the next map: compute the intermediate in a
register and avoid a trip to memory. If the operations can't be combined directly, run both over one
tile at a time so intermediate values can stay in cache. For a simple map like SAXPY, memory
bandwidth often limits speed before arithmetic does.

= Shared-memory OpenMP

== One process, one team

Threads share the process address space but have their own stacks and execution state. Pthreads
makes mechanics explicit: `pthread_create` starts a thread, `pthread_join` waits for a joinable
thread and collects its result, and a detached thread can't be joined. A mutex protects a critical
region; take multiple locks in a consistent order to avoid deadlock. A condition variable waits for
a shared predicate: test it in a `while` loop under the mutex. `pthread_cond_wait` releases the
mutex while waiting and reacquires it before returning. This handles early notifications and wakeups
when the predicate is still false.

OpenMP uses compiler directives, runtime functions (`<omp.h>`) and environment variables. Compile C
with `gcc -O2 -fopenmp main.c -o main`. `parallel` forks a team that *all* execute its block, then
joins at the end. Use `OMP_NUM_THREADS` or `num_threads(...)` to request a team size. Inside the
region, `omp_get_num_threads()` gives the actual team size and `omp_get_thread_num()` the thread's
ID. Print order is not guaranteed.

== Dividing the work and scoping variables

`omp for` splits iterations among an existing team; `omp parallel for` creates the team and splits
the work. The loop needs canonical bounds and a supported induction update, with no `break` out of
the loop. Iterations must be independent except for explicitly handled cases like reductions.

- `schedule(static)`: known assignment, low overhead, good default for uniform work.
  `dynamic, chunk` hands out batches on demand for uneven work. `guided` starts with larger batches
  and shrinks them. `schedule(runtime)` takes its policy from `OMP_SCHEDULE`.
- `collapse(2)` combines two eligible loop levels when the outer loop alone offers too little work.
  It does not remove dependencies.
- `sections`: different blocks of code, each executed once by one team member. `single`: one
  arbitrary team member runs the block. `masked` (default) uses the primary thread, like the older
  `master`. `simd` expresses parallelism across vector lanes, not a new team.

*Scope:* `shared` means one object for the team. `private` means a separate copy without copying in
the old value. `firstprivate` copies the original value in; `lastprivate` copies back from the
logically last iteration or section, not the last one to finish. Loop counters are private.
`default(none)` makes you think about which otherwise implicit variables need a scope clause.

```c
// a points to n values; use a reduction, not a shared sum += ...
double sum = 0.0;
#pragma omp parallel for default(none) shared(a, n) reduction(+:sum)
for (int i = 0; i < n; ++i)
    sum += a[i];
```

`sum += a[i]` is read, compute, write. Two threads can read the same old sum and lose one update. A
reduction creates private accumulators initialized to the operator's identity and combines them at
the end. Floating-point addition isn't exactly associative, so a different combination order can
change rounding.

== Synchronization

- `critical` allows one thread at a time in a region of code. Use the same name for regions
  protecting the same invariant. `atomic` protects one supported access or update to a location.
  Neither is as scalable as a reduction for a heavily contended sum.
- A `barrier` is a team rendezvous and provides memory ordering. All team members must encounter it
  in the same sequence. Don't put it on a path only one thread takes.
- `for`, `sections` and `single` normally have an implicit end barrier; `masked` does not. `nowait`
  removes the work-sharing barrier only. Use it when subsequent work doesn't need other threads'
  unfinished results. It doesn't remove the join at the end of `parallel`.

A plain shared flag, `volatile`, a print, or a delay isn't a synchronization protocol. *False
sharing* is a different problem: distinct variables on the same cache line can be race-free yet
cause the line to bounce between cores. Use local accumulators, separate hot per-thread slots, or
assign contiguous blocks instead of interleaving writes.

== Tasks for irregular work

Use `task` for recursion, irregular work, or a DAG rather than forcing everything into a loop.
Usually one thread creates tasks (`parallel` plus `single`) and the team executes them. Capture loop
indices with `firstprivate` if needed. `taskwait` waits for previously generated direct children of
the current task, not the team. `taskgroup` waits for the tasks in its region and their descendants.

```c
// a and b are shared variables that outlive these tasks.
#pragma omp parallel
#pragma omp single
{
    #pragma omp task depend(out:a)
    load(&a);
    #pragma omp task depend(in:a) depend(out:b)
    transform(a, &b);
    #pragma omp task depend(in:b)
    save(b);
}
```

`depend` matches storage locations of sibling tasks, in generation order. This gives
`load → transform → save` without a global barrier between stages; it does not infer edges from the
task bodies. `taskloop` chunks a loop into tasks; tune granularity (`grainsize`) and compare with a
dynamic `for` before paying task overhead.

== Measuring the result

Check the output first. Time elapsed wall time with `omp_get_wtime()` around equivalent work, warm
up and repeat. Record compiler flags, team size and affinity (`OMP_PLACES=cores`,
`OMP_PROC_BIND=close` are a starting point, not universal best settings).

At fixed size (*strong scaling*), speedup is $T_"base"/T_p$ and efficiency is speedup divided by
$p$. State whether $T_"base"$ is the best serial time or just the one-thread OpenMP time. For serial
fraction $f$, Amdahl's ideal bound is $1 / (f + (1-f)/p)$; even with unlimited workers, 10% serial
caps speedup at $10 times$. *Weak scaling* grows the problem to keep work per worker roughly
constant and asks whether elapsed time stays flat. If scaling stalls, check synchronization and task
overhead, load imbalance, bandwidth, cache behavior and NUMA placement.

= Collectives: reduce and scan

A map can work on each element separately. A collective combines information across elements.

== Reduce: one answer for the whole input

An associative operator can be regrouped into a tree. Preserve input order if the operator isn't
commutative. For $n$ elements, a balanced tree takes $n-1$ combines and has $Theta(log n)$ span
instead of a serial chain. In practice, workers or SIMD lanes reduce chunks locally, then the
partial results are combined. For a dot product, fuse the map (multiply each pair) with the sum
reduction rather than storing an intermediate vector.

== Scan: one answer for every prefix

Inclusive scan includes the current element; exclusive scan stops just before it, starting with the
identity. For addition on `[3, 1, 4, 2]`, the results are `[3, 4, 8, 10]` and `[0, 3, 4, 8]`. The
last exclusive value alone is not the total.

*Work-efficient tree scan:* sweep up to get the total of each subtree. Sweep down with the root
prefix set to the identity. The left child inherits the parent's prefix; the right child gets that
prefix combined with the left subtree total. At the leaves this gives the exclusive prefixes;
combine each with its own input to get inclusive results. Work is $Theta(n)$, span is
$Theta(log n)$.

*Tiled version:* scan each tile locally, scan tile totals to get offsets, then combine each local
prefix with its tile offset. Like reduce, scan can fuse with a preceding map. Prefix sums turn
counts into disjoint output offsets, which is why scans are useful for compaction and sorting.

= Data movement patterns

== Gather (pull) vs. scatter (push)

- *Gather:* `out[i] = in[index[i]]`. Parallelize over output slots. Two outputs can safely read the
  same input; every output slot has one writer. Output length is the index-array length, not
  necessarily the input length. Assume separate input and output buffers unless the in-place case is
  proven safe.
- *Scatter:* `out[index[i]] = in[i]`. Parallelize over input items. Two inputs can target the same
  slot, and some slots may be untouched. Decide what a collision means before parallelizing.

Regular gathers include *shifts* (define boundaries: default fill, repeat the edge, or wrap around),
*zip* (combine corresponding fields into records) and *unzip* (separate fields back into arrays).

*Scatter collision policies:* a *permutation* requires unique destinations (e.g., a transpose into a
separate buffer); *atomic scatter* commits one whole value but doesn't specify the winner; *merge
scatter* combines all contenders, e.g., histogram increments using an associative and commutative
merge; *priority scatter* picks the winner by a defined priority, e.g., depth in rendering, with a
tie rule if needed. Plain conflicting stores aren't a policy.

*PageRank, push to pull:* push walks each source's outgoing links and accumulates into many
destinations, which may need atomics. Pull builds incoming lists once, then each destination reads
its contributors and writes its own total. Build the lists by counting in-degrees, scanning the
counts for offsets, then filling the slots. The conversion pays off over $k$ iterations when
$T_"build" < k (T_"scatter" - T_"gather")$. Extra storage, irregular reads and uneven in-degrees
still matter.

== Scan-based reordering

*Pack (stable compaction):* mark retained inputs with a 1, exclusive-scan the mask with addition,
then scatter only the retained elements to their offsets. The output length is the sum of the mask.
For `[A,B,C,D,E]` with mask `[0,1,1,0,1]`, offsets are `[0,0,1,2,2]` and the output is `[B,C,E]`.
*Unpack* uses the same mask and ranks to restore retained values to their original positions;
discarded values need a fill or an existing value.

- *Split:* keep both categories, e.g., 0s first, then 1s. Scan each category's indicator for its
  local rank and add the total number of 0s to the ranks of the 1s. Order within each group is
  preserved; *unsplit* uses the original mask to reverse the move.
- *Bin:* split into $k$ categories. An item's destination is the total size of all earlier bins plus
  its rank within its own bin. Use multiple scans for a few bins, or sort by bin key (stably if
  within-bin order matters) when per-bin scans get expensive. The crossover is hardware- and
  workload-dependent.
- *Map + pack:* test each input and write only matches, useful when most inputs produce no output.
  *Expand:* let item $i$ produce $c_i$ outputs. Exclusive-scan the counts; item $i$ gets a disjoint
  range of length $c_i$ starting at its offset. Pack is the case $c_i in {0,1}$.

== Layout matters as much as the pattern

Split the data into non-overlapping partitions (often equal-sized blocks or tiles). *Segments* can
have unequal lengths and use offsets or start flags. Give each worker a clear ownership rule for
writes; reading neighboring data doesn't imply you can overwrite it.

*Array of structures* (AoS) keeps an item's fields together, good when you consume whole records.
*Structure of arrays* (SoA) keeps each field in a separate contiguous array, good for scanning one
field or SIMD across items. Think about which bytes each pass actually touches. Zip/unzip can
convert layouts, but the extra data movement needs to pay for itself.

#text(size: 12pt)[_Slide trail:_ Parallel Algorithms and Parallel Programming; Parallel Design;
  Patterns-a (including lecture 8); OpenMP (lecture 7 and Exercise Session 5); Patterns-b and
  Patterns-c (lectures 9 and 10).]
