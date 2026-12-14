// Repository-wide document primitives. The wrapper supplies reproducible inputs.
#let link-map = json(bytes(sys.inputs.at("link-map", default: "{}")))
#let guide(title, subtitle, body) = {
  set document(title: title, author: "Issy")
  set page(paper: "a4", margin: (x: 22mm, y: 20mm), numbering: "1")
  set text(font: "Libertinus Serif", size: 10.5pt, lang: "en")
  show math.equation: set text(font: "New Computer Modern Math")
  show raw: set text(font: "DejaVu Sans Mono")
  set par(justify: true, leading: 0.65em)
  set heading(numbering: "1.1")
  show link: it => {
    if type(it.dest) == str and it.dest in link-map and link-map.at(it.dest) != it.dest {
      underline(link(link-map.at(it.dest), it.body))
    } else {
      underline(it)
    }
  }
  text(size: 23pt, weight: "bold", title)
  parbreak()
  text(size: 11pt, fill: rgb("43566a"), subtitle)
  parbreak()
  body
}

#let source(path, label) = {
  let root = sys.inputs.at("repo-root", default: none)
  link(if root == none { "../" + path } else { root + "/" + path }, label)
}
#let note(body) = block(fill: rgb("eef3f7"), inset: 10pt, width: 100%, body)
#let status(kind, body) = note[#strong(kind + ":") #body]
