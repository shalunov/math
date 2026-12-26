import HeadFlipCodes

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
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}
open RawBudgetGame (tapePrefix rawCylinder)
open IU821Internal (Basis basicOpen opensCode wordCode openSequence)
variable [Infinite I]

def PositiveOn (_Z : TransitiveZF M) (P : R M → Prop) :=
  ∃ B : Basis, opensCode (fun _ => B) ∈ M ∧ fairHaar (basicOpen B)ᶜ ≠ 0 ∧
    ∀ r : R M, r.val ∉ basicOpen B → P r

theorem positive_mono {P Q : R M → Prop} (h : PositiveOn Z P) (g : ∀ x, P x → Q x) :
    PositiveOn Z Q := by
  obtain ⟨B,b,m,t⟩ := h
  exact ⟨B,b,m,fun r hr => g r (t r hr)⟩

theorem positive_typical (e : Numbering A) {P : Samples A → Prop}
    (inv : ∀ r t, (∀ i, {j | arr r i j ≠ arr t i j}.Finite) → P t → P r)
    (pos : PositiveOn Z (fun x => P (splitReal (compressed e) x))) :
    Typically e .fair P := by
  obtain ⟨B,hB,mass,h⟩ := pos
  obtain ⟨E,he,bound,test⟩ := saturate hB Z mass
  obtain ⟨w,hw,eq⟩ := conull_unpack e he bound
  refine ⟨w,hw,fun r hr => ?_⟩
  obtain ⟨m,hm⟩ := test (packM e r) ((eq _).mp hr)
  refine inv _ _ ?_ (h _ hm)
  intro i
  obtain ⟨k,hk⟩ := flips_finite m
  refine (finite_Iio k).subset ?_
  intro j diff
  change j < k
  by_contra! le
  apply diff
  have same := congrFun (congrFun (congrArg arr (split_pack e r)) i) j
  rw [split_spec] at same ⊢
  exact same.symm.trans (by
    simp only [rowsOf,shifted,ClassHitTests.rawXor,
      hk _ (le.trans (Nat.right_le_pair ((compressed e).num i) j)),Bool.false_eq_true,
      ite_eq_right,not_false_eq_true])

def Linked (e : Numbering A) (a : Samples A) (f : Output A hS)
    (F : Finset I) (x y : R M) :=
  f (draw a (splitReal e x)) =
    f (draw a (splice F (splitReal e x) (splitReal e y)))

theorem positive_capture (e : Numbering A) (a : Samples A) (f : Output A hS)
    (F : Finset I)
    (pos : PositiveOn Z fun x => PositiveOn Z (Linked (compressed e) a f F x)) :
    Capture e a f .fair := by
  let P := fun r : Samples A => PositiveOn Z fun y =>
    f (draw a r) = f (draw a (splice F r (splitReal (compressed e) y)))
  have inv (r t : Samples A) (d : ∀ i, {j | arr r i j ≠ arr t i j}.Finite) (h : P t) : P r := by
    apply positive_mono h
    intro y eq
    have e' := finite_changes a r t d
    have ee : ∀ i ∈ F, actualDegree (MissingMass.join ((a i).val,(r i).val)) =
        actualDegree (MissingMass.join ((a i).val,(t i).val)) :=
      fun i _ => congrArg (fun u : Inputs A => original (u i)) e'
    rwa [e',splice_draw _ _ _ _ F ee]
  obtain ⟨w,hw,h⟩ := positive_typical e (P:=P) inv pos
  apply (whole_class e a f .fair).mpr
  refine ⟨F,w,hw,fun r hr => ?_⟩
  let Q := fun t => f (draw a r) = f (draw a (splice F r t))
  have keepQ (u v : Samples A) (d : ∀ i, {j | arr u i j ≠ arr v i j}.Finite)
      (ok : Q v) : Q u := by
    have hd : draw a (splice F r u) = draw a (splice F r v) := by
      apply finite_changes
      intro i
      by_cases hi : i ∈ F
      · simp [arr,splice,hi]
      · simpa only [arr,splice,ite_eq_right hi] using d i
    exact ok.trans (congrArg f.fn hd.symm)
  obtain ⟨v,hv,t⟩ := positive_typical e (P:=Q) keepQ (h r hr)
  exact ⟨v,hv,fun u hu => congrArg (cell S) (t u hu).symm⟩

end InternalRHead
