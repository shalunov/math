import HeadLowerBound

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
open ClassHitTests (rawXor rawXor_add_cancel rawXor_translate_cont)
open IU821Internal (Piece Works onSet omitSet yesSet IFun IPred tiny)
open RawBudgetGame (Word)
open Filter Topology

def maskRows (p : ℕ) := Finset.range p.unpair.1
def offset (p : ℕ) (x y : Tape) := blend (maskRows p) (rawXor (flips p) x) y
def perturb (p : ℕ) (z : Tape) := blend (maskRows p) (flips p) z

theorem perturb_approx (p : ℕ) (z : Tape) (k : ℕ) :
    ∃ q, Freezes p q ∧ k ≤ q.unpair.1 ∧ Agree k (perturb p z) (flips q) := by
  let l := p.unpair.1+k+1
  obtain ⟨m,hm⟩ := mask (perturb p z) l
  let q := Nat.pair l m
  have eq : q.unpair.1 = l := by simp [q]
  have lt : p.unpair.1 < q.unpair.1 := by rw [eq]; unfold l; omega
  have big : k ≤ q.unpair.1 := by rw [eq]; unfold l; omega
  have agree : Agree l (perturb p z) (flips q) := by
    intro i hi
    simp [flips,q,hi,hm i hi]
  refine ⟨q,⟨lt,?_⟩,big,agree_restrict agree (by rwa [← eq])⟩
  intro i hi
  by_cases il : i < l
  · rw [← agree i il]
    simp [perturb,blend,maskRows,hi]
  · have h : ¬ i < p.unpair.1 := by unfold l at il; omega
    simp [flips,h,eq,il]

theorem offset_eq (p : ℕ) (x z : Tape) :
    rawXor (perturb p z) x = offset p x (rawXor x z) := by
  unfold offset
  rw [ClassHitTests.rawXor_comm x z]
  funext i
  by_cases h : i.unpair.1 ∈ maskRows p <;> simp [perturb,blend,h,rawXor]

namespace Window
variable (W : Window Z)

theorem bond_meas (n : ℕ) : MeasurableSet {p : Tape × Tape | W.Bond n p.1 p.2} := by
  apply IsClosed.measurableSet
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  obtain ⟨k,t⟩ := not_forall.mp (show ¬ W.Bond n p.1 p.2 from hp)
  have go : ∀ q ∈ PiNat.cylinder p.1 k ×ˢ PiNat.cylinder p.2 k,
      ¬ W.Bond n q.1 q.2 :=
    fun q h u => u k (W.reject_grows (not_not.mp t) le_rfl
      (agree_symm (PiNat.mem_cylinder_iff.mp h.1)) (agree_symm (PiNat.mem_cylinder_iff.mp h.2)))
  exact ⟨_,fun q h => go q h,(PiNat.isOpen_cylinder _ _ _).prod (PiNat.isOpen_cylinder _ _ _),
    PiNat.mem_cylinder_iff.mpr fun _ _ => rfl,PiNat.mem_cylinder_iff.mpr fun _ _ => rfl⟩

def Rel (n p : ℕ) (x : Tape) : Set Tape := {y | W.Bond n x (offset p x y)}

theorem rel_meas (n p : ℕ) (x : Tape) : MeasurableSet (W.Rel n p x) := by
  have t : Measurable (offset p x) := (blend_meas _).comp (measurable_const.prodMk measurable_id)
  exact (measurable_const.prodMk t) (W.bond_meas n)

theorem perturb_bound {n p : ℕ} {δ : ℝ≥0∞}
    (lower : ∀ q, Freezes p q → δ ≤ fairHaar (W.test n q.unpair.1 (flips q))) (z : Tape) :
    δ ≤ fairHaar {x | W.Bond n x (rawXor (perturb p z) x)} := by
  let C := fun k => W.test n k (perturb p z)
  have anti : Antitone C := fun _ _ le => W.test_subset le (agree_self _ _)
  have t := tendsto_measure_iInter_atTop
    (s:=C) (μ:=fairHaar) (fun i => (W.test_clopen n i _).1.measurableSet.nullMeasurableSet)
    anti ⟨0,measure_ne_top _ _⟩
  have eq : {x | W.Bond n x (rawXor (perturb p z) x)} = ⋂ k, C k := by
    ext x
    rw [mem_iInter]
    rfl
  rw [eq]
  apply ge_of_tendsto' t
  intro k
  obtain ⟨q,f,hk,hq⟩ := perturb_approx p z k
  exact (lower q f).trans (measure_mono (W.test_subset hk hq))

/-- Here the auxiliary coordinate z is an independent translation.
For each fixed x, replacing z by x xor z leaves its law unchanged. -/
theorem average {n p : ℕ} {δ : ℝ≥0∞}
    (lower : ∀ q, Freezes p q → δ ≤ fairHaar (W.test n q.unpair.1 (flips q))) :
    δ ≤ ∫⁻ x, fairHaar (W.Rel n p x) ∂fairHaar := by
  let U := {q : Tape × Tape | W.Bond n q.1 (rawXor (perturb p q.2) q.1)}
  have mp : Measurable (perturb p) :=
    (blend_meas _).comp (measurable_const.prodMk measurable_id)
  have mx : Measurable (uncurry rawXor) := ClassHitTests.rawXor_cont.measurable
  have mu : MeasurableSet U :=
    (measurable_fst.prodMk (mx.comp ((mp.comp measurable_snd).prodMk measurable_fst))) (W.bond_meas n)
  have same (x : Tape) : fairHaar (Prod.mk x ⁻¹' U) = fairHaar (W.Rel n p x) := by
    have e : Prod.mk x ⁻¹' U = rawXor x ⁻¹' W.Rel n p x := by
      ext z
      simp only [U,Rel,mem_preimage,mem_ofPred_eq,offset_eq]
    rw [e,← Measure.map_apply (rawXor_translate_cont x).measurable (W.rel_meas n p x),
      show fairHaar.map (rawXor x) = fairHaar from InvariantsUniversality.JPCube.fairHaar_translate x]
  simp_rw [← same]
  rw [← Measure.prod_apply mu,Measure.prod_apply_symm mu]
  calc
    δ = ∫⁻ _ : Tape, δ ∂fairHaar := by simp
    _ ≤ _ := lintegral_mono (fun z => W.perturb_bound lower z)

end Window
end InternalRHead
