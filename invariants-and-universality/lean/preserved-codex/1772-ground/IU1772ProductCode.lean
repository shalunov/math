import IU1772Cardinals
/-! Canonical set codes for the very same full pointwise product.
The exceptional ordinals are in the ground by transitivity alone. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1350000
noncomputable section
universe u
namespace MixedBV.Ground
open IUActualGroundForcing
variable {P : Type u} [Preorder P]

open Cardinal Order SparseSpectrum EastonBV EastonGround

def numbering (P : Type u) : P ≃ (#P).ord.ToType :=
  Classical.choice (Cardinal.eq.mp (mk_ord_toType (#P)).symm)

def standard (P : Type u) : Coding P where
  tag := fun p => atOrd (#P).ord (numbering P p)
  inj := fun _ _ h => (numbering P).injective (listed_inj _ h)

theorem standard_carrier (P : Type u) : (standard P).carrier = ord (#P).ord := by
  apply ZFSet.ext
  intro z
  rw [Coding.carrier,ZFSet.mem_range]
  constructor
  · rintro ⟨p,rfl⟩
    exact listed _ (numbering P p)
  · intro hz
    obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp hz
    obtain ⟨p,rfl⟩ := (numbering P).surjective i
    exact ⟨p,rfl⟩

structure Contains (P : Type u) [Preorder P] (M : ZFSet.{u}) : Prop where
  down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M
  carrier : (standard P).carrier ∈ M
  order : (standard P).orderCode ∈ M

def stage {M : ZFSet.{u}} (h : Contains P M) : Stage P :=
  ⟨standard P,M,h.down,h.carrier,h.order⟩

theorem Contains.ordinal {M : ZFSet.{u}} (h : Contains P M) {ν : Cardinal.{u}} (lt : ν < #P) :
    ord ν.ord ∈ M := by
  have e := h.carrier
  rw [standard_carrier] at e
  exact h.down e (ZFSet.mk_mem_iff.mpr (ordPreset_mem_of_lt (ord_lt_ord.mpr lt)))

variable {κ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
    {d : ∀ i, Factor (A.ν i)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

theorem product_order (d : ∀ i, Factor (A.ν i)) {M : ZFSet.{u}}
    (h : Contains (ProductOrder d) M) (p q : ProductOrder d) :
    (stage h).forcing.le ((stage h).iso p) ((stage h).iso q) ↔ ∀ i, p i ≤ q i :=
  (stage h).le _ _

theorem site_small (d : ∀ i, Factor (A.ν i)) (i : Index κ) :
    A.ν i < #(ProductOrder d) := by
  classical
  let p : ProductOrder d := fun i => Classical.choice (d i).nonempty
  have onto : Function.Surjective (fun q : ProductOrder d => q i) :=
    fun y => ⟨Function.update p i y,Function.update_self _ _ _⟩
  have le := mk_le_of_surjective onto
  rw [(d i).size] at le
  exact (lt_succ _).trans ((lt_succ _).trans_le le)

theorem product_separated (hκ : κ.IsSingular) (s : OnSites A S gch d) (i : Index κ) :
    MixedNames.Separated (ProductOrder d) (A.ν i).ord.ToType (succ (succ (A.ν i))) :=
  ((MixedNames.full_product_continuum hκ A (fun j => (d j).carrier)
    (fun j => (d j).D) (fun j => (d j).dense) (fun j => (d j).denseClosed)
    (fun j => (d j).size) gch (fun j => (d j).outer) s.mixed.newSubsets).1 i).2

def Gap (P : Type u) [Preorder P] (S : Stage P) {G : Set S.forcing.Conditions}
    (hG : Generic S.forcing G) (ν : Cardinal.{u}) : Prop :=
  ord ν.ord ∈ S.M ∧
  (∃ E : (succ (succ ν)).ord.ToType → Name (PosetRO P),
    (∀ i, Name.mem (E i) (MixedNames.powerName ν.ord) = ⊤) ∧
    (∀ i j, i ≠ j → Name.beq (E i) (E j) = ⊥) ∧
    ∃ i, ¬ Stage.LocalName hG (E i) ∧ S.encode (E i) ∉ S.M) ∧
  ¬ HasPowerLower (extension S.forcing G) ν (succ (succ ν))

theorem product_gap (hκ : κ.IsSingular) (s : OnSites A S gch d) {M : ZFSet.{u}}
    (h : Contains (ProductOrder d) M) (hM : ModelsGround M)
    {G : Set (stage h).forcing.Conditions} (hG : Generic (stage h).forcing G) (i : Index κ) :
    Gap (ProductOrder d) (stage h) hG (A.ν i) := by
  have hv := h.ordinal (site_small d i)
  have eq := gch _ (A.regular i).aleph0_le
  exact ⟨hv,Stage.missing_at_site hM hG eq hv (product_separated hκ s i),
    no_checked_jump eq _ _⟩
end MixedBV.Ground
end
