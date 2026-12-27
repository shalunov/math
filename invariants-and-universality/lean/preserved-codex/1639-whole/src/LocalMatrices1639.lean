import NamedForms1639

/-! The antisymmetric part and the corrected powers are computed
on the actual intersections of the selected pieces. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B : Type} [CompleteBooleanAlgebra B] {p q r : B} {κ μ : Cardinal.{0}}
variable {C : Type} [CommGroup C] {G H : Type} [Group G] [Group H]
    {m n : ℕ}
variable {C' : Type} [CommGroup C'] {T : Canvas μ B C'} {L : Fiber μ B}
  {hg : ClassTwo L.Point} {U : Projection T L.congruence hg} {l : ℕ}
  {A : Type} [AddCommGroup A] {t : A →+ A →+ Additive C} {h : ∀ x : A, m • x = 0}
open PairingGroup

theorem power_eq {D : EqValue B G} {x y : G} (h : p ≤ D.eq x y) (d : ℕ) :
    p ≤ D.eq (x^d) (y^d) := by
  rw [← project_eq,map_pow,map_pow,(project_eq p D _ _).mpr h]

theorem matrix (Z : Core B C) (J : Subgroup.center L.Point →* C)
    (W : U.Basis n l) (hs : #W.S ≤ K) (ht : LocalHandles Z.D n t) :
    ∃ (u : W.S → Index B Choice) (r c : W.S → Choice → A),
      (∀ i a, W.deg i • r i a = 0 ∧ W.deg i • c i a = 0) ∧
      (∀ i a, (u i).piece a ≤ Z.D.eq (t (r i a) (c i a)).toMul 1) ∧
      ∀ i j a b, (u i).piece a ⊓ (u j).piece b ≤
        Z.D.eq (t (r i a) (c j b) - t (r j b) (c i a)).toMul (J (W.mark i j)) := by
  classical
  let s := toOrdinalSlots hs
  let F (i j : W.S) := Additive.ofMul (J (W.mark i j))
  have skew (i j : W.S) : -F j i = F i j := by
    have he : (W.mark j i)⁻¹ = W.mark i j := Subtype.ext (commutatorElement_inv _ _)
    unfold F
    rw [← ofMul_inv,← map_inv,he]
  have van (i j : W.S) : W.deg i • F i j = 0 := by
    apply (add_zero_iff _ _).mpr
    change (J (W.mark i j)) ^ W.deg i = 1
    rw [← map_pow]
    have hz : W.mark i j ^ W.deg i = 1 := by
      apply Subtype.ext
      change ⁅W.g i,W.g j⁆ ^ W.deg i = 1
      rw [← show ⁅W.g i ^ W.deg i,W.g j⁆ = ⁅W.g i,W.g j⁆ ^ W.deg i from
        map_pow (leftComm hg _) _ _]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (W.central i) _).symm
    rw [hz,map_one]
  let M (i j : W.S) := if s i < s j then F i j else 0
  have hm (i j : W.S) : W.deg i • M i j = 0 ∧ W.deg j • M i j = 0 := by
    unfold M
    split
    · refine ⟨van i j,?_⟩
      rw [← skew i j,smul_neg,van,neg_zero]
    exact ⟨smul_zero _,smul_zero _⟩
  have he (i j : W.S) : M i j - M j i = F i j := by
    rcases lt_trichotomy (s i) (s j) with h|h|h
    · simp [M,h,h.not_gt]
    · obtain rfl := s.injective h
      have hz : W.mark i i = 1 := Subtype.ext (commutatorElement_self _)
      rw [sub_self]
      unfold F
      rw [hz,map_one,ofMul_one]
    simp [M,h,h.not_gt,skew]
  obtain ⟨u,r,c,hk,hv⟩ := ht W.S hs W.deg W.divides M hm
  refine ⟨u,r,c,hk,fun i a => ?_,fun i j a b => ?_⟩
  · have hd := hv i i a a
    simp only [inf_idem,M,lt_self_iff_false,ite_false,toMul_zero] at hd
    exact hd
  change _ ≤ Z.D.eq _ (F i j).toMul
  rw [← he,sub_eq_add_neg,sub_eq_add_neg]
  exact mulEq (hv i j a b) (invEq ((inf_comm _ _).le.trans (hv j i b a)))

theorem corrected (Z : Core B C) (J : Subgroup.center L.Point →* C)
    (W : U.Basis n l) (hb : Bounds m n L.Point) (hd : n ∣ m) (i : W.S) :
    ∃ c : C, c^m = 1 ∧ c^W.deg i = J (topPower W i) := by
  by_cases h0 : W.deg i = 0
  · have ht : topPower W i = 1 := Subtype.ext (by
      change W.g i ^ W.deg i = 1
      rw [h0,pow_zero])
    exact ⟨1,one_pow _,by rw [ht,map_one,one_pow]⟩
  obtain ⟨c,hc⟩ := Z.root (J (topPower W i)) _ h0
  obtain ⟨d,he⟩ := (W.divides i).trans hd
  have hpow : topPower W i ^ d = 1 := by
    apply Subtype.ext
    change (W.g i ^ W.deg i) ^ d = 1
    rw [← pow_mul,← he]
    exact hb.powers _
  exact ⟨c,by rw [he,pow_mul,hc,← map_pow,hpow,map_one],hc⟩

end IU1639.NamedGroup.Successive
