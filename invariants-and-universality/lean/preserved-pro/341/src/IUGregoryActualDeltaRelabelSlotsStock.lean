import IUGregoryCanonicalDeltaWFPartCore

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

def relabelSlots : {n : ℕ} → DeltaFormula n → {m : ℕ} → (Fin n → Fin m) → DeltaFormula m
  | _, .equal i j, _, f => .equal (f i) (f j)
  | _, .mem i j, _, f => .mem (f i) (f j)
  | _, .neg p, _, f => (p.relabelSlots f).neg
  | _, .and p q, _, f => (p.relabelSlots f).and (q.relabelSlots f)
  | _, .boundedExists j p, m, f =>
    .boundedExists (f j) (p.relabelSlots (Fin.snoc (Fin.castSucc ∘ f) (Fin.last m)))

theorem realize_relabelSlots {D : Type u} (R : D → D → Prop)
    {n : ℕ} (p : DeltaFormula n) {m : ℕ} (f : Fin n → Fin m) (t : Fin m → D) :
    (p.relabelSlots f).realize R t ↔ p.realize R (t ∘ f) := by
  induction p generalizing m with
  | equal i j => rfl
  | mem i j => rfl
  | neg p ih => exact not_congr (ih f t)
  | and p q ihP ihQ => exact and_congr (ihP f t) (ihQ f t)
  | boundedExists j p ih =>
    change (∃ d, R d (t (f j)) ∧ (p.relabelSlots _).realize R (Fin.snoc t d)) ↔
      ∃ d, R d (t (f j)) ∧ p.realize R (Fin.snoc (t ∘ f) d)
    apply exists_congr
    intro d
    have e : Fin.snoc t d ∘ Fin.snoc (Fin.castSucc ∘ f) (Fin.last m) =
        Fin.snoc (t ∘ f) d := by
      funext a
      refine Fin.lastCases ?_ (fun i => ?_) a <;> simp [Function.comp_apply]
    exact and_congr_right' ((ih _ _).trans (e ▸ Iff.rfl))

end DeltaFormula
end InvariantsUniversality.GregoryFragment
