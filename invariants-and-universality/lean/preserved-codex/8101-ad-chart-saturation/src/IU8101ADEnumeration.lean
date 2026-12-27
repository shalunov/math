import LN8111Enumeration

/-! Specialize only the DC-dependent proof terms reached from the public
enumeration. The sole change at the leaves is IU8111.ad_choice in place of
IU8111.dc_choice. Every new term is checked by the kernel against its type
with AD as hypothesis. No proof or implication of DC is used. -/
open Lean Lean.Elab.Command in
run_cmd do
  let env ← getEnv
  let mut pending := [``IU8111DC.LN.lusin_novikov]
  let mut used : NameSet := {}
  let mut leaf := false
  for _ in [:512] do
    let n :: rest := pending | break
    if used.contains n then
      pending := rest
      continue
    let some (.thmInfo t) := env.find? n | throwError "Expected a public proof {n}"
    let mut need := []
    for k in t.value.getUsedConstantsAsSet.toList do
      if k == ``IU8111.dc_choice then
        leaf := true
        continue
      if used.contains k then continue
      let some s := env.find? k | throwError "Missing proof input {k}"
      if s.type.getUsedConstantsAsSet.contains ``IU8111.DC then
        need := k :: need
    unless need.isEmpty do
      pending := need ++ pending
      continue
    let rename := fun (k : Name) => `IU8101.ADSpecialization ++ k
    let replace := fun (e : Expr) => e.replace fun z => do
      let .const k ls := z | none
      if k == ``IU8111.DC then return .const ``IU823FO.AD ls
      if k == ``IU8111.dc_choice then return .const ``IU8111.ad_choice ls
      if used.contains k then return .const (rename k) ls
      none
    let v := {t with name := rename n, type := replace t.type, value := replace t.value}
    if v.type.hasSorry || v.value.hasSorry then throwError "Incomplete term {n}"
    liftCoreM <| addDecl (.thmDecl v)
    IO.println s!"specialized {n}"
    used := used.insert n
    pending := rest
  unless pending.isEmpty && leaf do throwError "Unexpected public dependency graph"

open IU823FO IU8111 IU8111DC.LN
namespace IU8101.FO
universe u

/-- The original disjoint graph, domain, code book, coverage and readback
conclusions on the same model. -/
theorem ad_enumeration (M : Model.{u}) (ad : AD M) (P : Triple M → Prop)
    (b : (triple M).Borel P)
    (t : ∀ p : Plays M, AtMostCountable M (fun y => P (p,y))) :
    ∃ G D, Enumeration P G D :=
  IU8101.ADSpecialization.IU8111DC.LN.lusin_novikov M ad P b t

end IU8101.FO
