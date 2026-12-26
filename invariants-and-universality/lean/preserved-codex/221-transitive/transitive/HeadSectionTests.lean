import HeadProductLists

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

theorem inside_prefix (Z : TransitiveZF M) (x : Tape) (k : ℕ) :
    ∃ y : R M, Agree k x y.val := by
  obtain ⟨u,h,hu⟩ := prefix_long x k
  exact ⟨⟨prefixOf u,(prefix_code (T:=N Z) (Num.const u)).memM 0⟩,
    fun j hj => hu j (hj.trans h)⟩

theorem tape_of_tests (Z : TransitiveZF M) (P : ℕ → ℕ → R M → Prop)
    (hp : D (((N Z).prod (N Z)).prod (Box.real Z)) (fun t => P t.1.1 t.1.2 t.2)) :
    openSequence M (fun n => {x | ∃ k, ∃ y : R M, P n k y ∧ Agree k x y.val}) := by
  let D₀ := {t : (ℕ × ℕ) × R M // P t.1.1 t.1.2 t.2}
  let G := (N Z).prod (N Z)
  let T := G.prod (Box.real Z)
  let H := Box.make Z (fun p : D₀ => T.c p.val) hp.restrict
  let B : ℕ → Basis := fun n w => ∃ k, ∃ y : R M, P n k y ∧ tapePrefix y.val k = w
  have a := V.fst G (Box.real Z)
  have n := (V.fst (N Z) (N Z)).comp (r:=Prod.fst) a
  have k : Num T (fun t => t.1.2) := (V.snd (N Z) (N Z)).comp (r:=Prod.fst) a
  have u := codeTapeWord (r:=fun t : (ℕ × ℕ) × R M => t.2.val) (V.snd G (Box.real Z)) k
  have f := (n.pairing u).comp (r:=fun t : D₀ => t.val) (V.self H)
  have eq : opensCode B = ZFSet.range (fun t : D₀ => pair (nat t.val.1.1)
      (wordCode (tapePrefix t.val.2.val t.val.1.2))) := by
    apply ZFSet.ext
    intro x
    rw [IU821Internal.opensCode,ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨⟨⟨i,w⟩,m,r,h,hu⟩,rfl⟩
      change tapePrefix r.val m = w at hu
      exact ⟨⟨((i,m),r),h⟩,congrArg (fun q => pair (nat i) (wordCode q)) hu⟩
    · rintro ⟨⟨⟨⟨i,m⟩,r⟩,h⟩,rfl⟩
      exact ⟨⟨(i,tapePrefix r.val m),m,r,h,rfl⟩,rfl⟩
  refine ⟨B,eq.symm ▸ f.image,fun i => ?_⟩
  ext x
  constructor
  · rintro ⟨j,r,h,hr⟩
    exact ⟨_,⟨j,r,h,rfl⟩,(ClassHitTests.rawCylinder_at r.val j).symm ▸
      (PiNat.mem_cylinder_iff.mpr hr)⟩
  · rintro ⟨w,⟨j,r,h,rfl⟩,hx⟩
    rw [ClassHitTests.rawCylinder_at] at hx
    exact ⟨j,r,h,PiNat.mem_cylinder_iff.mp hx⟩

theorem code_by_prefix (Z : TransitiveZF M) (E : ℕ → Set Tape)
    (P : ℕ → ℕ → R M → Prop)
    (hp : D (((N Z).prod (N Z)).prod (Box.real Z)) (fun t => P t.1.1 t.1.2 t.2))
    (he : ∀ n x, x ∈ E n ↔ ∃ k, ∀ y : R M, Agree k x y.val → P n k y)
    (sound : ∀ n k y, P n k y → ∀ x, Agree k x y.val → x ∈ E n) :
    openSequence M E := by
  have eq : E = fun n => {x | ∃ k, ∃ y : R M, P n k y ∧ Agree k x y.val} := by
    funext n
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk⟩ := (he n x).mp hx
      obtain ⟨y,hy⟩ := inside_prefix Z x k
      exact ⟨k,y,hk y hy,hy⟩
    · rintro ⟨k,y,p,hy⟩
      exact sound _ _ _ p x hy
  rw [eq]
  exact tape_of_tests Z P hp

/-- Compact clopen section tests can use internal points exclusively.
The converse tests all ambient cylinders by density, not by counting
model reals with the ambient measure. -/
theorem small_clopen (Z : TransitiveZF M) {D : Set Tape} (h : IsClopen D) (m : ℕ) :
    fairHaar D ≤ (2⁻¹ : ℝ≥0∞)^m ↔
      ∃ b, ∀ y : R M, y.val ∈ D → banned m b y.val := by
  rw [← ENNReal.inv_pow]
  constructor
  · intro le
    obtain ⟨b,hb⟩ := clopen_bannable h m le
    exact ⟨b,fun y => hb y.val⟩
  · rintro ⟨b,hb⟩
    refine (measure_mono ?_).trans (ban_cost m b)
    intro x hx
    obtain ⟨l,hl,hc⟩ := depth_clopen h (m+b.unpair.1)
    obtain ⟨y,hy⟩ := inside_prefix Z x l
    have mem := hc x hx y.val fun i hi => (hy i hi).symm
    exact ban_ext (hb y mem) (agree_restrict hy hl)

end InternalRHead
