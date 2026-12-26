import HeadValidity

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
variable {S : Setoid (R M)} {hS : Internal Z S}
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_to)
open InvariantsUniversality.Chapter8.DegreeObstructions (actual_degree_finite_flip)

/-- The internal list depends only on degrees, including under genuine
rowwise finite changes, with no uniform bound on the changed positions. -/
theorem finite_changes (a r s : Samples A) (h : ∀ i, {j | arr r i j ≠ arr s i j}.Finite) :
    draw a r = draw a s := by
  apply map_ext
  intro i
  apply original_inj
  rw [draw_original,draw_original]
  obtain ⟨k,hk⟩ := (h i).bddAbove
  let x := MissingMass.join ((a i).val,(r i).val)
  let y := MissingMass.join ((a i).val,(s i).val)
  have he (j : ℕ) (hj : j ≥ 2*(k+1)) : x j = y j := by
    have hi : arr r i (j/2) = arr s i (j/2) := by
      by_contra ne
      exact (show ¬ j/2 ≤ k by omega) (hk ne)
    change (r i).val (j/2) = (s i).val (j/2) at hi
    simp only [x,y,MissingMass.join,hi]
  have hh : ∃ n, ∀ j ≥ n, rawXor y x j = false := by
    refine ⟨2*(k+1),fun j hj => ?_⟩
    simp only [rawXor,he j hj]
    cases y j <;> rfl
  have eq := actual_degree_finite_flip y (rawXor y x) hh
  rw [rawXor_translate_to] at eq
  exact eq

/-- External description on the trace of a *coded* good set. The external
function is allowed on every original degree tuple. -/
def Trace (e : Numbering A) (a : Samples A) (f : Output A hS) (m : Mode) :=
  ∃ (F : Finset I) (g : (↥F → ActualDegrees) → Quotient S), Typically e m fun r =>
    f (draw a r) = g (fun i : ↥F =>
      actualDegree (MissingMass.join ((a i.val).val,(r i.val).val)))

/-- For coded witnesses, external degree agreement exactly reflects to an
actual internal total graph. No definability of the external g is required. -/
theorem trace_iff_head (e : Numbering A) (a : Samples A) (f : Output A hS) (m : Mode) :
    Trace e a f m ↔ Head e a f m := by
  constructor
  · rintro ⟨F,g,w,hw,h⟩
    apply reflectHead e a f m F w hw
    intro r s hr hs he
    have eq := (h r hr).trans ((congrArg g (funext fun i : ↥F => he i.val i.property)).trans
      (h s hs).symm)
    obtain ⟨t,ht⟩ := Quotient.mk_surjective (f (draw a r))
    exact ⟨t,(cell_iff t).mpr ht,(cell_iff t).mpr (ht.trans eq)⟩
  · rintro ⟨F,g,w,hw,h⟩
    let d : Inputs (subIndex A F) → (↥F → ActualDegrees) :=
      fun z i => original (z i)
    have hd : Injective d := fun _ _ he =>
      map_ext fun i => original_inj (congrFun he i)
    refine ⟨F,Function.extend d g.fn (fun _ => f (draw a a)),w,hw,?_⟩
    intro r hr
    exact (h r hr).trans (hd.extend_apply g.fn _ (keep F (draw a r))).symm

/-- No single representative is needed in this formulation. Both directions
use the whole internal class, on one common typical set of fillers. -/
theorem whole_class (e : Numbering A) (a : Samples A) (f : Output A hS) (m : Mode) :
    Capture e a f m ↔ ∃ F : Finset I, Typically e m fun r =>
      Typically e m fun t =>
        cell S (f (draw a (splice F r t))) = cell S (f (draw a r)) := by
  constructor
  · rintro ⟨F,w,hw,p⟩
    refine ⟨F,w,hw,fun r hr => ?_⟩
    obtain ⟨u,hu,v,hv,q⟩ := p r hr
    exact ⟨v,hv,fun t ht => congrArg (cell S)
      (((cell_iff u).mp (q t ht)).symm.trans ((cell_iff u).mp hu))⟩
  · rintro ⟨F,w,hw,p⟩
    refine ⟨F,w,hw,fun r hr => ?_⟩
    obtain ⟨v,hv,q⟩ := p r hr
    obtain ⟨u,hu⟩ := Quotient.mk_surjective (f (draw a r))
    exact ⟨u,(cell_iff u).mpr hu,v,hv,fun t ht =>
      (cell_iff u).mpr (hu.trans (cell_inj S (q t ht)).symm)⟩

/-- A proposition defining the still missing infinite-index step.
This definition supplies no proof. -/
def InfiniteCapture (Z : TransitiveZF M) : Prop :=
  ∀ {I : Type} [Infinite I] {A : SortM Z I} (e : Numbering A) (a : Samples A)
    {S : Setoid (R M)} (hS : Internal Z S), CountableClasses Z S →
    ∀ f : Output A hS, ∀ m, Capture e a f m

/-- Both independent heads, as a reduction to the explicitly named missing step. -/
theorem transfer (cap : InfiniteCapture Z) (e : Numbering A) (a : Samples A)
    (cnt : CountableClasses Z S) (f : Output A hS) :
    Head e a f .fair ∧ Head e a f .category := by
  cases finite_or_infinite I with
  | inl h => exact finite_both e a f
  | inr h =>
    exact ⟨of_capture e a f .fair (cap e a hS cnt f .fair),
      of_capture e a f .category (cap e a hS cnt f .category)⟩

end InternalRHead
