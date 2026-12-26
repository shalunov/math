import MixedSupportGateReady

/-! Normalize the owner's gate tests on a legal proper prefix. For a
pair of images, both target vertices must be present to read a negative
edge from the prefix graph. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "T" => Stage θ
local notation "V" => Stage (succ ν)
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

def Sign {U : Type u} [Preorder U] (p : U) (b : PosetRO U) (f : Prop) : Prop :=
  (f → condition p ≤ b) ∧ (¬f → condition p ≤ bᶜ)

private theorem sign_iff {U : Type u} [Preorder U] {p : U} {a b : PosetRO U} {f : Prop}
    (h : Sign p b f) : condition p ⊓ a = condition p ⊓ b ↔ Sign p a f := by
  by_cases hf : f
  · rw [inf_eq_left.mpr (h.1 hf)]
    exact ⟨fun he => ⟨fun _ => inf_eq_left.mp he,fun hn => (hn hf).elim⟩,
      fun hs => inf_eq_left.mpr (hs.1 hf)⟩
  have neg (c : PosetRO U) : condition p ≤ cᶜ ↔ condition p ⊓ c = ⊥ :=
    le_compl_iff_disjoint_right.trans disjoint_iff
  rw [(neg b).mp (h.2 hf)]
  exact ⟨fun he => ⟨fun hp => (hf hp).elim,fun _ => (neg a).mpr he⟩,
    fun hs => (neg a).mp (hs.2 hf)⟩

theorem image_test_iff (F : Realization g) {t : T} (p : g.Before t) (x y z w : V)
    (hz : z ∈ p.val.2.graph.vertices) (hw : w ∈ p.val.2.graph.vertices) :
    p.val ∈ g.two t (.image x z) (.image y w) ↔
      (x = y ↔ z = w) ∧ Sign p (F.bit t x y) (p.val.2.graph.edge z w) := by
  rw [((F.tests t) p).2,stageTwoTest_maps]
  exact and_congr_right' (sign_iff ⟨(g.head (Iio t)).edge_pos p (x := z) (y := w),
    (g.head (Iio t)).edge_neg p (x := z) (y := w) hz hw⟩)

theorem one_test_iff (F : Realization g) {t : T} (p : g.Before t) (x z : V) :
    p.val ∈ g.one t (.image x z) ↔
      x < z ∧ condition p.val.1 ≤ printedAllowedValue (F.chain t) x (check (L z)) := by
  classical
  rw [((F.tests t) p).1,stageOneTest]
  by_cases h : x < z
  · rw [ite_eq_left h,PrefixHead.prepPull_forces]
    exact ⟨fun hp => ⟨h,hp⟩,And.right⟩
  rw [ite_eq_right h]
  exact ⟨fun hp => (roSet_bot p ((condition_le_iff _ _).mp hp)).elim,fun hx => (h hx.1).elim⟩

theorem outside_one (F : Realization g) {t : T} (p : g.Before t) (z : V) :
    p.val ∈ g.one t (.outside z) := by
  rw [((F.tests t) p).1,stageOneTest]
  exact le_top

theorem outside_outside (F : Realization g) {t : T} (p : g.Before t) (z w : V) :
    p.val ∈ g.two t (.outside z) (.outside w) := by
  rw [((F.tests t) p).2,stageTwoTest]
  exact le_top

private theorem different_targets {U : Type u} [Preorder U] (p : U) (z w : V)
    [Decidable (z = w)] : condition p ≤ (if z = w then ⊥ else ⊤) ↔ z ≠ w := by
  by_cases h : z = w
  · rw [ite_eq_left h]
    exact iff_of_false (fun hp => roSet_bot p ((condition_le_iff _ _).mp hp)) (fun hn => hn h)
  rw [ite_eq_right h]
  exact iff_of_true le_top h

theorem outside_image (F : Realization g) {t : T} (p : g.Before t) (z y w : V) :
    p.val ∈ g.two t (.outside z) (.image y w) ↔ z ≠ w := by
  rw [((F.tests t) p).2,stageTwoTest]
  exact different_targets p z w

theorem image_outside (F : Realization g) {t : T} (p : g.Before t) (x z w : V) :
    p.val ∈ g.two t (.image x z) (.outside w) ↔ z ≠ w := by
  rw [((F.tests t) p).2,stageTwoTest]
  exact different_targets p z w

#print axioms image_test_iff
#print axioms one_test_iff
#print axioms outside_one
#print axioms outside_outside
#print axioms outside_image
#print axioms image_outside
end MixedSupport.Gate
end
