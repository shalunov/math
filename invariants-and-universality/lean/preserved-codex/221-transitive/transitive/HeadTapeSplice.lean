import HeadSectionTests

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

def blend (F : Finset ℕ) (x y : Tape) : Tape :=
  fun j => if j.unpair.1 ∈ F then x j else y j

theorem blend_meas (F : Finset ℕ) : Measurable (uncurry (blend F)) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i.unpair.1 ∈ F
  · simp only [uncurry,blend,ite_eq_left h]
    exact ((measurable_pi_apply i).comp (measurable_fst (α:=Tape) (β:=Tape)))
  · simp only [uncurry,blend,ite_eq_right h]
    exact ((measurable_pi_apply i).comp (measurable_snd (α:=Tape) (β:=Tape)))

theorem blend_law (F : Finset ℕ) :
    (fairHaar.prod fairHaar).map (uncurry (blend F)) = fairHaar := by
  let ν := fairHaar.prod fairHaar
  have prob : IsProbabilityMeasure (ν.map (uncurry (blend F))) :=
    ⟨by rw [Measure.map_apply (blend_meas F) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply flip_unique
  intro a
  have eq : flipBy a ∘ uncurry (blend F) =
      uncurry (blend F) ∘ Prod.map (flipBy a) (flipBy a) := by
    funext x j
    by_cases h : j.unpair.1 ∈ F <;> simp [uncurry,blend,h,flipBy]
  have t : fairHaar.map (flipBy a) = fairHaar := InvariantsUniversality.JPCube.fairHaar_translate a
  rw [Measure.map_map (flip_left a) (blend_meas F),eq,
    ← Measure.map_map (blend_meas F) ((flip_left a).prodMap (flip_left a)),
    ← Measure.map_prod_map _ _ (flip_left a) (flip_left a),t]

theorem blend_code (F : Finset ℕ) {r u : α → Tape}
    (hr : V T (fun a => IU1082.real (r a))) (hu : V T (fun a => IU1082.real (u a))) :
    V T (fun a => IU1082.real (blend F (r a) (u a))) := by
  have d : D (N Z) (fun i => i ∈ F) := by
    refine ⟨_,finite_code F nat Z.natural Z,fun i => ?_⟩
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨j,hj⟩ => IU1082.nat_injective hj ▸ j.property,fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
  apply V.real
  have j := Num.last T
  have m := d.comp (r:=fun t : α × ℕ => t.2.unpair.1) j.left.v
  have a := j.v.mem (hr.up (N Z))
  have b := j.v.mem (hu.up (N Z))
  apply ((m.and a).or (m.not.and b)).congr
  intro p
  by_cases h : p.2.unpair.1 ∈ F <;> simp [h,blend,IU1082.mem_real]

def partOpen (B : Basis) (k : ℕ) (x : Tape) := ∃ i ≤ k, B (tapePrefix x i)

theorem part_move {B : Basis} {k : ℕ} {x y : Tape}
    (h : partOpen B k x) (a : Agree k x y) : partOpen B k y := by
  obtain ⟨i,hi,t⟩ := h
  have he : tapePrefix x i = tapePrefix y i := by
    unfold tapePrefix
    congr 1
    exact funext fun j => a _ (j.isLt.trans_le hi)
  exact ⟨i,hi,he ▸ t⟩

theorem part_all (B : Basis) (x : Tape) :
    x ∈ basicOpen B ↔ ∃ k, partOpen B k x := by
  constructor
  · rintro ⟨w,h,t⟩
    exact ⟨w.length,w.length,le_rfl,by rwa [show tapePrefix x w.length = w from t]⟩
  · rintro ⟨_,i,_,h⟩
    refine ⟨_,h,?_⟩
    rw [ClassHitTests.rawCylinder_at]
    exact PiNat.mem_cylinder_iff.mpr fun _ _ => rfl

theorem blend_agree (F : Finset ℕ) {k : ℕ} {x y u v : Tape}
    (a : Agree k x y) (b : Agree k u v) :
    Agree k (blend F x u) (blend F y v) := by
  intro i hi
  unfold blend
  rw [a i hi,b i hi]

def pieceTest (B : Basis) (F : Finset ℕ) (x : Tape) (k : ℕ) : Set Tape :=
  {y | partOpen B k (blend F x y)}

theorem piece_clopen (B : Basis) (F : Finset ℕ) (x : Tape) (k : ℕ) :
    IsClopen (pieceTest B F x k) := by
  have h (y z : Tape) (a : Agree k y z) : y ∈ pieceTest B F x k → z ∈ pieceTest B F x k :=
    fun hy => part_move hy (blend_agree F (fun _ _ => rfl) a)
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    exact ⟨PiNat.cylinder y k,fun z hz t => hy (h z y (PiNat.mem_cylinder_iff.mp hz) t),
      PiNat.isOpen_cylinder _ _ _,PiNat.mem_cylinder_iff.mpr fun _ _ => rfl⟩
  · apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    exact ⟨PiNat.cylinder y k,fun z hz =>
      h y z (fun i hi => (PiNat.mem_cylinder_iff.mp hz i hi).symm) hy,
      PiNat.isOpen_cylinder _ _ _,PiNat.mem_cylinder_iff.mpr fun _ _ => rfl⟩

theorem codePart {B : ℕ → Basis} (hB : opensCode B ∈ M) {r : α → Tape}
    (hr : V T (fun a => IU1082.real (r a))) (hn : Num T x) (hk : Num T y) :
    D T (fun a => partOpen (B (x a)) (y a) (r a)) := by
  have i := Num.last T
  have w := codeTapeWord (hr.up (N Z)) i
  have h := ((hn.v.up (N Z)).pairing w).mem (V.const hB)
  exact D.some (N Z) ((i.le (hk.up (N Z))).and
    (h.congr (q:=fun t : α × ℕ => B (x t.1) (tapePrefix (r t.1) t.2))
      fun _ => IU821Internal.opens_entry))

end InternalRHead
