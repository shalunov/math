import HeadDenseNumbering
import HeadPackedSections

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
open InvariantsUniversality.JPCube (fairHaar_translate)

def flipBy (a x : Tape) : Tape := fun i => if a i then !x i else x i

theorem flip_meas : Measurable (uncurry flipBy) := by
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun t : Tape × Tape => (t.1 i,t.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_of_finite (fun t : Bool × Bool => if t.1 then !t.2 else t.2)).comp h

theorem flip_left (a : Tape) : Measurable (flipBy a) :=
  flip_meas.comp (measurable_const.prodMk measurable_id)

theorem flip_unique (ν : Measure Tape) [IsProbabilityMeasure ν]
    (h : ∀ a, ν.map (flipBy a) = ν) : ν = fairHaar := by
  apply Measure.ext
  intro D hD
  let g : Tape → ℝ≥0∞ := D.indicator (fun _ => 1)
  have mg : Measurable g := measurable_const.indicator hD
  have l (x : Tape) : (∫⁻ y, g (flipBy x y) ∂ν) = ν D := by
    rw [← lintegral_map mg (flip_left x),h]
    simp [g,hD]
  have r (y : Tape) : (∫⁻ x, g (flipBy x y) ∂fairHaar) = fairHaar D := by
    have eq (x : Tape) : flipBy x y = flipBy y x := by
      funext i
      unfold flipBy
      cases x i <;> cases y i <;> rfl
    have v : fairHaar.map (flipBy y) = fairHaar := fairHaar_translate _
    simp_rw [eq]
    rw [← lintegral_map mg (flip_left y),v]
    simp [g,hD]
  have swap := lintegral_lintegral_swap (μ:=fairHaar) (ν:=ν)
    (f:=fun x y => g (flipBy x y)) (mg.comp flip_meas).aemeasurable
  simpa only [l,r,lintegral_const,measure_univ,mul_one] using swap

def packRows (b : I ≃ ℕ) (r : I → Tape) : Tape :=
  fun n => r (b.symm n.unpair.1) n.unpair.2

theorem pack_meas (b : I ≃ ℕ) : Measurable (packRows b) :=
  Measurable.of_eval fun n =>
    (measurable_pi_apply n.unpair.2).comp (measurable_pi_apply (b.symm n.unpair.1))

/-- The law is computed before restricting the coded test to model points. -/
theorem pack_law (b : I ≃ ℕ) :
    (Measure.infinitePi (fun _ : I => fairHaar)).map (packRows b) = fairHaar := by
  let μ := Measure.infinitePi (fun _ : I => fairHaar)
  have prob : IsProbabilityMeasure (μ.map (packRows b)) :=
    ⟨by rw [Measure.map_apply (pack_meas b) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply flip_unique
  intro a
  let v := fun i j => a (Nat.pair (b i) j)
  let g := fun (r : I → Tape) i => flipBy (v i) (r i)
  have mg : Measurable g := Measurable.of_eval fun i =>
    (flip_left (v i)).comp (measurable_pi_apply i)
  have same : μ.map g = μ := by
    have t := Measure.infinitePi_map_pi (fun _ : I => fairHaar)
      (f:=fun i => flipBy (v i)) (fun i => flip_left _)
    have e (i : I) : fairHaar.map (flipBy (v i)) = fairHaar := fairHaar_translate _
    simpa only [e] using t
  have eq : flipBy a ∘ packRows b = packRows b ∘ g := by
    funext r n
    simp [packRows,g,v,flipBy]
  change (μ.map (packRows b)).map (flipBy a) = μ.map (packRows b)
  rw [Measure.map_map (flip_left a) (pack_meas _),eq,
    ← Measure.map_map (pack_meas _) mg,same]

variable [Infinite I]

theorem packed_layout (e : Numbering A) (r : Samples A) (u : Listing Z) :
    packRows (denseEquiv e) (arr r) = layout (compressed e) r u := by
  funext k
  obtain ⟨l,j,rfl⟩ : ∃ l j, k = Nat.pair l j := ⟨_,_,(Nat.pair_unpair k).symm⟩
  obtain ⟨i,rfl⟩ := compressed_onto e l
  rw [layout_used]
  change packRows (denseEquiv e) (arr r) (Nat.pair (denseEquiv e i) j) = _
  simp [packRows]

theorem pack_code (e : Numbering A) :
    V (arrayBox A) (fun r => IU1082.real (packRows (denseEquiv e) (arr r))) := by
  let u := centre (numIndex Z) 0
  let T := arrayBox A
  have c := codeLayout (compressed e) (r:=Prod.fst) (u:=fun _ => u)
    (V.fst T (N Z)) (V.const ((arrayBox (naturals Z)).mem u)) (Num.last T)
  exact V.real (x:=fun r => packRows (denseEquiv e) (arr r)) (c.congr fun p =>
    by rw [packed_layout e p.1 u])

def packM (e : Numbering A) (r : Samples A) : R M :=
  ⟨packRows (denseEquiv e) (arr r),(pack_code e).memM r⟩

theorem split_pack (e : Numbering A) (r : Samples A) :
    splitReal (compressed e) (packM e r) = r := by
  apply arr_inj
  rw [split_spec]
  funext i j
  change packRows (denseEquiv e) (arr r) (Nat.pair (denseEquiv e i) j) = _
  simp [packRows]

end InternalRHead
