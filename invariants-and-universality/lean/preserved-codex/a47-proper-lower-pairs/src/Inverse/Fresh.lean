import Inverse.InternalK
import FirstJump.Internal.Shifted.Density
import FirstJump.Minima.Internal.Null
import YuFixedNull
import YuProgram
import Lean

/-!
Transport only the reachable proof of LeastPred.Internal.recover from the
retained Chapter 8 object files. No old module is rebuilt or shadowed.
The two unavailable constants are mapped to checked local declarations.
Inverse.OneGeneric is the identical formula from Native. The finite
union argument below is from FirstJump/Internal/Estimates/Content.lean.
All transported names are private to the Inverse.Fresh namespace.
Each expression is submitted to Lean.addDecl, then independently replayed
by leanchecker on the resulting object. No axiom or opaque is accepted.
-/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open Classical
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {P : Real M → Prop} {n : N M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800

theorem coverUnion {E B : Real M} {j k : N M} (d : Region M P) (l : Local n P)
    (u : ∀ x, P x → OpenAt E j x ∨ OpenAt B k x) :
    ∃ m, n ≤ m ∧ ∀ x, P x → stage E j m x ∨ stage B k m x := by
  let H := fun i x => n ≤ i ∧ (P x → stage E j i x ∨ stage B k i x)
  have z : ChoiceDef M H := fun i x => ((Num.const _).le i).and
    ((d x).imp ((stageD (RV.const _) (Num.const _) i x).or
      (stageD (RV.const _) (Num.const _) i x)))
  have loc (i) : Local i (H i) := fun x y h t => ⟨t.1,fun p =>
    (t.2 (l y x (fun b r => (h _ (tll r t.1)).symm) p)).imp
      (stageL _ _ _ _ _ h) (stageL _ _ _ _ _ h)⟩
  have r (x) : ∃ i, H i x := by
    by_cases p : P x
    · rcases u x p with v|v
      · obtain ⟨i,q⟩ := (covered E x j).mp v
        exact ⟨plus n i,leP _ _,fun _ => .inl (stage_mono (leQ _ _) _ q)⟩
      obtain ⟨i,q⟩ := (covered B x k).mp v
      exact ⟨plus n i,leP _ _,fun _ => .inr (stage_mono (leQ _ _) _ q)⟩
    exact ⟨n,refl _,fun g => (p g).elim⟩
  obtain ⟨m,y⟩ := bounded_stage z loc
    (fun _ _ s x v => ⟨ll v.1 s,fun p =>
      (v.2 p).imp (stage_mono s x) (stage_mono s x)⟩) r
  exact ⟨m,(y (IU823FO.view M M.empty)).1,fun x => (y x).2⟩

open Lean Elab Command in
run_cmd do
  let root := `LeastPred.Internal.recover
  let env ← getEnv
  let mut terms : Std.HashMap Name ConstantInfo := {}
  let pins ← IO.FS.lines "evidence/ProofInput.sha256"
  for pin in pins do
    let some file := (pin.splitOn "  ")[1]? | throwError "malformed proof input"
    let (data,_) ← Lean.readModuleData (System.FilePath.mk file)
    for c in data.constants do
      terms := terms.insert c.name c
  let resolve := fun (n : Name) =>
    if n == `FirstJump.Prescribed.Internal.OneGeneric then ``Inverse.OneGeneric
    else if n == `FirstJump.Internal.Estimates.compact_union then ``Inverse.coverUnion
    else if env.contains n then n
    else `Inverse.Fresh ++ n
  let relocate := fun (e : Expr) => e.replace fun
    | .const n ls => some (.const (resolve n) ls)
    | _ => none
  let mut needed : NameSet := {}
  let mut queue := #[root]
  for _ in [:terms.size + 1] do
    if queue.isEmpty then break
    let mut next : Array Name := #[]
    for n in queue do
      if needed.contains n || env.contains (resolve n) then continue
      let some c := terms[n]? | throwError "missing dependency {n}"
      if c.isUnsafe then throwError "unsafe proof input {n}"
      needed := needed.insert n
      for k in c.getUsedConstantsAsSet do
        next := next.push k
    queue := next
  unless needed.toList.length == 86 do throwError "unexpected proof dependency count"
  let mut left := needed.toList
  for _ in [:left.length] do
    if left.isEmpty then break
    let mut next : List Name := []
    for n in left do
      let some c := terms[n]? | throwError "missing constant {n}"
      let cur ← getEnv
      if c.getUsedConstantsAsSet.toList.all (fun d => cur.contains (resolve d)) then
        let decl ← match c with
          | .thmInfo t => pure (Declaration.thmDecl { t with
              name := resolve n, type := relocate t.type, value := relocate t.value,
              all := t.all.map resolve })
          | .defnInfo t => pure (Declaration.defnDecl { t with
              name := resolve n, type := relocate t.type, value := relocate t.value,
              all := t.all.map resolve })
          | _ => throwError "expected a theorem or a definition at {n}"
        liftCoreM (Lean.addDecl decl)
      else next := n :: next
    left := next.reverse
  unless left.isEmpty do throwError "unresolved proof inputs {left}"

open FirstJump.Internal.Shifted (AE)

theorem fresh_recovery (ad : AD M) (A G : Real M) (g : OneGeneric A G) :
    AE (fun r => ∀ V Z, TLe V (join (join A G) r) → TLe Z (join (join A G) r) →
      MartinLof (join A V) Z → TLe G (join (join A V) Z) → TLe G (join A V)) :=
  Inverse.Fresh.LeastPred.Internal.recover ad A G g

end Inverse
