import MixedSupportTail

/-! # Factoring an isolated head for §17.7.2

Use the public join of the full earlier product and the original last
coordinate. Its exact inverse is restriction to these two factors.
The comparison of Boolean covering numbers works with actual assigned
names in both orders.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section

universe u
namespace MixedSupport
open Set Order Cardinal EastonGround EastonBV EastonBV.Name SparseSpectrum MixedNames

variable {P U V J : Type u} [Preorder P] [Preorder U]

def ofOrderIso (e : P ≃o U) : Projection P U where
  read := e
  mono := e.monotone
  lift _ q h := ⟨e.symm q,(e.symm.monotone h).trans_eq (e.symm_apply_apply _),e.apply_symm_apply _⟩
  onto := e.surjective

theorem captures_orderIso (e : P ≃o U) (X : Type u) :
    (ofOrderIso e).Captures X := by
  intro g p
  refine ⟨p,le_rfl,fun x => (ofOrderIso e.symm).pull (g x),?_⟩
  intro x q _
  rw [Projection.read_condition,Projection.read_condition]
  change (condition q ≤ g x ↔ condition (e.symm (e q)) ≤ g x)
  rw [e.symm_apply_apply]

theorem orderIso_cover_iff (e : P ≃o U) (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y) (p : P) :
    BelowBooleanCover L J p ↔ BelowBooleanCover L J (e p) :=
  (ofOrderIso e).cover_iff L hL (captures_orderIso _ _) (captures_orderIso _ _) p

theorem orderIso_number (e : P ≃o U) (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y) (p : P) :
    namedLocalHostNumber L p = namedLocalHostNumber L (e p) := by
  apply congrArg sInf
  ext k
  constructor
  · rintro ⟨J,hJ,h⟩
    exact ⟨J,hJ,(orderIso_cover_iff e L hL p).mp h⟩
  · rintro ⟨J,hJ,h⟩
    exact ⟨J,hJ,(orderIso_cover_iff e L hL p).mpr h⟩

/-- Split the inclusive head on the actual dependent order. -/
def splitInclusive {I : Type u} [LinearOrder I] (Q : I → Type u) [∀ i, Preorder (Q i)]
    (i : I) : ((j : Iic i) → Q j) ≃o (((j : Iio i) → Q j) × Q i) where
  toFun p := (fun j => p ⟨j,le_of_lt j.property⟩,p ⟨i,le_rfl⟩)
  invFun p := DeltaCount.joinClosedHead i p.1 p.2
  left_inv := by
    intro p
    funext j
    obtain ⟨j,hj⟩ := j
    rcases (mem_Iic.mp hj).eq_or_lt with rfl | h
    · exact DeltaCount.joinClosedHead_here _ _
    · exact DeltaCount.joinClosedHead_earlier _ _ ⟨j,h⟩
  right_inv p := Prod.ext (funext (fun j => DeltaCount.joinClosedHead_earlier p.1 p.2 j))
    (DeltaCount.joinClosedHead_here p.1 p.2)
  map_rel_iff' := by
    intro p q
    constructor
    · intro h j
      obtain ⟨j,hj⟩ := j
      rcases (mem_Iic.mp hj).eq_or_lt with rfl | hji
      · exact h.2
      · exact h.1 ⟨j,hji⟩
    · exact fun h => ⟨fun j => h _,h _⟩

variable {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
  (A : GroundScale κ θ) (Q : Index κ → Type u) [∀ i, Preorder (Q i)]
  (D : ∀ i, Q i → Prop)
  (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
  (hclosed : ∀ i, ClosedBelow (A.ν i) (Subtype (D i)))
  (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
  (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
  (hcc : ∀ i, DeltaCount.ChainCondition (succ (succ (A.ν i))) (@SparseNames.Compatible (Q i) _))

include hκ hsize gch

omit [∀ i, Preorder (Q i)] in
/-- Both the literal earlier size and the printed exponent enlarged to
at least aleph-zero work. This includes the empty product of size one. -/
theorem earlier_exponents (i : Index κ) :
    let ε := #((j : Iio i) → Q j)
    let t := succ (A.ν i)
    ε < A.ν i ∧ max ℵ₀ ε < A.ν i ∧ t ^ ε = t ∧ t ^ max ℵ₀ ε = t := by
  let ε := #((j : Iio i) → Q j)
  have hε : ε < A.ν i := (A.product_bounds hκ Q hsize gch).1 i
  have hω : ℵ₀ ≤ κ.ord.cof :=
    Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (Cardinal.isSuccLimit_ord hκ.aleph0_le))
  have hw := hω.trans_lt (A.width i)
  have hm := max_lt hw hε
  have hne : ε ≠ 0 := mk_ne_zero_iff.2
    ⟨fun j => Classical.choice (inhabited_blocks A Q hsize j)⟩
  exact ⟨hε,hm,(block_exponents hw.le gch hε.le hne).2,
    (block_exponents hw.le gch hm.le (aleph0_pos.trans_le (le_max_left _ _)).ne').2⟩

include hdense hclosed hcc

theorem factored_head_cover_iff (i : Index κ) (J : Type u) (p : Full Q) :
    BelowBooleanCover (ordLabel (succ (A.ν i)).ord) J p ↔
      BelowBooleanCover (ordLabel (succ (A.ν i)).ord) J ((fun j : Iio i => p j),p i) :=
  (isolated_head_cover_iff hκ A Q D hdense hclosed hsize gch hcc i J p).trans
    (orderIso_cover_iff (splitInclusive Q i) _ (ordLabel_inj _) _)

theorem factored_head_number (i : Index κ) (p : Full Q) :
    namedLocalHostNumber (ordLabel (succ (A.ν i)).ord) p =
      namedLocalHostNumber (ordLabel (succ (A.ν i)).ord) ((fun j : Iio i => p j),p i) :=
  (isolated_head_number hκ A Q D hdense hclosed hsize gch hcc i p).trans
    (orderIso_number (splitInclusive Q i) _ (ordLabel_inj _) _)

end MixedSupport
