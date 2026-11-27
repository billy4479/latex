#import "@preview/physica:0.9.7": *

#let template(
  titleString: none,
  author: none,
  date: "today",
  toc: true,
  header: true,
  nameInFooter: true,
  font: "Libertinus Serif",
  fontSize: 14pt,
  margin: (x: 2em, y: 4em),
  bigHeading: true,
  pageBreaksAfterHeadings: false,
  horizontalInlineFractions: true,
  numberEquationsAtHeader: 2,
  doc,
) = {
  set text(font: font, size: fontSize)
  set par(justify: true)

  assert(numberEquationsAtHeader <= 2, message: "TODO: not implemented")
  assert(
    numberEquationsAtHeader >= 0,
    message: "numberEquationsAtHeader should be greater than 0",
  )

  import "@preview/hydra:0.6.2": hydra
  set page(
    paper: "a4",
    margin: margin,
    numbering: "1 of 1",
    header: context {
      if (here().page() != 1 and header) {
        emph(upper(hydra(1)))
        h(1fr)
        emph(hydra(2))
        line(length: 100%)
      }
    },
    footer: context {
      set align(center)
      set text(fontSize - 2pt)
      link(
        (page: 1, x: 0pt, y: 0pt),
        counter(page).display(
          "1 of 1",
          both: true,
        ),
      )
      if (nameInFooter) {
        linebreak()
        author
      }
    },
  )

  let linkColor = aqua.darken(20%).saturate(40%)
  show ref: it => underline(text(linkColor, it))
  show link: it => underline(text(linkColor, it))

  set heading(numbering: "1.")

  // https://sitandr.github.io/typst-examples-book/book/snippets/math/numbering.html
  /// original author: laurmaedje

  show heading.where(level: 2): it => {
    if numberEquationsAtHeader >= 2 {
      counter(math.equation).update(0)
    }
    it
  }
  show heading.where(level: 1): it => {
    if numberEquationsAtHeader >= 1 {
      counter(math.equation).update(0)
    }
    it
  }

  // import "@preview/equate:0.3.2": equate
  // show: equate.with(breakable: true, sub-numbering: true)

  set math.equation(
    numbering: n => {
      if numberEquationsAtHeader == 1 {
        numbering("(1.1)", counter(heading).get().first(), n)
      } else if numberEquationsAtHeader == 2 {
        let count = counter(heading).get()
        let h1 = count.first()
        let h2 = count.at(1, default: 0)
        numbering("(1.1.1)", h1, h2, n)
      } else {
        numbering("(1)", n)
      }
    },
    supplement: "Eq.",
  )

  // end

  show math.equation.where(block: false): set math.frac(
    style: if horizontalInlineFractions { "horizontal" } else { "vertical" },
  )

  show heading.where(level: 1): it => {
    if bigHeading {
      text(it, size: fontSize + 14pt)
    } else {
      it
    }
  }
  show heading.where(level: 2): it => {
    if bigHeading {
      text(it, size: fontSize + 8pt)
    } else {
      it
    }
  }
  show heading.where(level: 3): it => {
    if bigHeading {
      text(it, size: fontSize + 5pt)
    } else {
      it
    }
  }
  show heading.where(level: 4): it => {
    if bigHeading {
      text(it, size: fontSize + 2pt)
    } else {
      it
    }
  }
  show title: it => {
    if bigHeading {
      text(it, size: fontSize + 30pt)
    } else {
      it
    }
  }

  align(center)[
    #title[ * #titleString * ]

    #text(fontSize + 5pt, date)

    #text(author)
  ]

  show heading.where(level: 1): it => {
    if pageBreaksAfterHeadings {
      pagebreak()
    }
    it
  }

  set terms(
    separator: "\n",
  )

  set list(indent: 0.5em)
  set enum(indent: 0.5em)

  if (toc) {
    outline()
    if pageBreaksAfterHeadings {
      pagebreak()
    }
  }

  doc
}
