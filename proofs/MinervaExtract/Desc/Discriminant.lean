import Aeneas.Data.Discriminant

open Lean Elab Command

namespace Desc

syntax (name := qualifiedDiscriminant) "desc_discriminant" ident ("["num,*"]")? : attr

/- Reuse the pinned generator, qualifying only the anonymous instance. Its
   reader keeps the original fully qualified name and generated body. -/
initialize qualifiedDiscriminantAttribute : AttributeImpl ← do
  let attrImpl : AttributeImpl := {
    name := `qualifiedDiscriminant
    descr := "Generate type-qualified discriminant instances"
    add := fun declName stx _ => do
      let original ← match stx with
        | `(attr| desc_discriminant $ty) => `(attr| discriminant $ty)
        | `(attr| desc_discriminant $ty [$values,*]) => `(attr| discriminant $ty [$values,*])
        | _ => throwUnsupportedSyntax
      let (ty, values) ← Aeneas.Discriminant.elabReadDiscriminantAttribute original
      liftCommandElabM do
        let commands ← liftTermElabM
          (Aeneas.Discriminant.generateReadDiscriminantCmds declName ty values)
        match commands with
        | [reader, inst] =>
          withScope (fun scope => { scope with currNamespace := .anonymous }) (elabCommand reader)
          withScope (fun scope => { scope with currNamespace := declName }) (elabCommand inst)
        | _ => throwError "unexpected discriminant generator output"
  }
  registerBuiltinAttribute attrImpl
  pure attrImpl

end Desc
