import IU1077Lamps
import IU1077Centre
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.GroupTheory.SpecificGroups.Cyclic

set_option autoImplicit false
open scoped Classical commutatorElement Pointwise
namespace IU1077
noncomputable section
open Function Subgroup InvariantsUniversality.RankCut
variable {U J D K : Type} [Group U] [Group J] [Group D] [Group K]

theorem countable_fg (J : Type) [Group J] [Group.FG J] : Countable J := by
  obtain ⟨α,_,φ,hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG J)
  exact hφ.countable

theorem simple_center (J : Type) [Group J] [Infinite J] [IsSimpleGroup J] :
    center J = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center J) with h|h
  · exact h
  let := Group.commGroupOfCenterEqTop h
  exact (IsSimpleGroup.prime_card (α := J)).ne_zero.elim Nat.card_eq_zero_of_infinite

theorem perfect_lifts [Group.IsPerfect U] [Group.FG J] (π : U →* J) (hπ : Surjective π)
    (hc : π.ker ≤ center U) : Group.FG U := by
  obtain ⟨s,hs,fs⟩ := Group.fg_iff.mp (inferInstance : Group.FG J)
  let t := surjInv hπ '' s
  let H := Subgroup.closure t
  have onto : H.map π = ⊤ := by
    unfold H t
    rw [MonoidHom.map_closure, Set.image_image]
    simpa only [surjInv_eq, Set.image_id'] using hs
  have dec (x : U) : ∃ y ∈ H, ∃ z ∈ center U, x = y * z := by
    have hx : π x ∈ H.map π := by rw [onto]; trivial
    obtain ⟨y,hy,he⟩ := mem_map.mp hx
    exact ⟨y,hy,y⁻¹ * x, hc (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,inv_mul_cancel])),
      (mul_inv_cancel_left y x).symm⟩
  have hh : _root_.commutator U ≤ H := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    obtain ⟨a,ha,z,hz,rfl⟩ := dec x
    obtain ⟨b,hb,w,hw,rfl⟩ := dec y
    rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_center_iff.mp hz _).symm, mul_one, mul_inv_cancel, one_mul,
      commutatorElement_mul_right_eq_mul_conj, commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_center_iff.mp hw _), mul_one, mul_inv_cancel_right, commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
  exact Group.fg_iff.mpr ⟨t,H.eq_top_iff'.mpr (fun _ =>
    hh Group.IsPerfect.mem_commutator),fs.image _⟩

def QuasiFinite (J : Type) [Group J] : Prop :=
  ∀ H : Subgroup J, H ≠ ⊤ → Finite H

theorem all_fg [Group.FG J] (hq : QuasiFinite J) (H : Subgroup J) : H.FG := by
  by_cases h : H = ⊤
  · rw [h]
    exact (Subgroup.fg_iff _).mpr (Group.fg_iff.mp inferInstance)
  exact (Subgroup.fg_iff _).mpr ⟨H, Subgroup.closure_eq H,
    Set.finite_coe_iff.mp (hq H h)⟩

theorem product_all_fg [Group.FG J] [Group.FG D] (hj : QuasiFinite J)
    (hd : QuasiFinite D) (H : Subgroup (J × D)) : H.FG := by
  let p := MonoidHom.fst J D
  let i := MonoidHom.inr J D
  obtain ⟨s,hs,fs⟩ := (Subgroup.fg_iff _).mp (all_fg hj (H.map p))
  obtain ⟨t,ht,ft⟩ := (Subgroup.fg_iff _).mp (all_fg hd (H.comap i))
  have existsL (a : s) : ∃ x ∈ H, p x = a.val := by
    apply mem_map.mp
    rw [← hs]
    exact subset_closure a.property
  choose l hl he using existsL
  have : Finite s := fs.to_subtype
  let S := Set.range l ∪ i '' t
  let A := Subgroup.closure S
  have h3 : A ≤ H := by
    apply (Subgroup.closure_le H).mpr
    rintro _ (⟨a,rfl⟩|⟨a,ha,rfl⟩)
    · exact hl a
    change a ∈ H.comap i
    rw [← ht]
    exact subset_closure ha
  refine (Subgroup.fg_iff _).mpr ⟨S,le_antisymm h3 ?_,
    (Set.finite_range l).union (ft.image _)⟩
  have h1 : H.map p ≤ A.map p := by
    rw [← hs, Subgroup.closure_le]
    exact fun a ha => mem_map.mpr ⟨l ⟨a,ha⟩,subset_closure (Or.inl ⟨_,rfl⟩),he _⟩
  have h2 : H.comap i ≤ A.comap i := by
    rw [← ht, Subgroup.closure_le]
    exact fun a ha => subset_closure (Or.inr ⟨a,ha,rfl⟩)
  intro x hx
  obtain ⟨y,hy,hyx⟩ := mem_map.mp (h1 (mem_map.mpr ⟨x,hx,rfl⟩))
  have heq : i (y.2⁻¹ * x.2) = y⁻¹ * x := Prod.ext
    (show (1 : J) = y.1⁻¹ * x.1 by rw [show y.1 = x.1 from hyx,inv_mul_cancel]) rfl
  have hb : y.2⁻¹ * x.2 ∈ H.comap i := mem_comap.mpr
    (heq.symm ▸ H.mul_mem (H.inv_mem (h3 hy)) hx)
  have hh := mem_comap.mp (h2 hb)
  rw [heq] at hh
  exact (mul_inv_cancel_left y x) ▸ A.mul_mem hy hh

theorem countable_subgroups [Group.FG J] [Group.FG D] (hj : QuasiFinite J)
    (hd : QuasiFinite D) : Countable (Subgroup (J × D)) := by
  have := countable_fg J
  have := countable_fg D
  apply Set.countable_univ_iff.mp
  exact (IU1077FiniteKernelCountability.countable_fg_subgroups (J × D)).mono
    (fun H _ => product_all_fg hj hd H)

/-- The moving factor modulo the centre, forgetting all the lamps. -/
def baseMap (π : U →* J) (D : Type) [Group D] : Wr (U × D) →* J × D :=
  (π.prodMap (MonoidHom.id D)).comp Wr.top

theorem baseMap_onto (π : U →* J) (hπ : Surjective π) :
    Surjective (baseMap π D) := by
  rintro ⟨j,d⟩
  obtain ⟨u,rfl⟩ := hπ j
  exact ⟨Wr.move (u,d),rfl⟩

theorem baseMap_metabelian (π : U →* J) (hc : π.ker ≤ center U) :
    ⁅⁅(baseMap π D).ker, (baseMap π D).ker⁆, ⁅(baseMap π D).ker, (baseMap π D).ker⁆⁆ =
      (⊥ : Subgroup (Wr (U × D))) := by
  have h (x : Wr (U × D)) (hx : x ∈ (baseMap π D).ker) :
      x.right ∈ center (U × D) := by
    have hh : (π x.right.1, x.right.2) = (1 : J × D) := MonoidHom.mem_ker.mp hx
    rw [Subgroup.center_prod]
    exact ⟨hc (MonoidHom.mem_ker.mpr (congrArg Prod.fst hh)),
      (show x.right.2 = 1 from congrArg Prod.snd hh).symm ▸ (center D).one_mem⟩
  have sub : ⁅(baseMap π D).ker,(baseMap π D).ker⁆ ≤ (Wr.top (D := U × D)).ker := by
    apply Subgroup.commutator_le.mpr
    intro x hx y _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp (h x hx) y.right).symm
  apply eq_bot_iff.mpr
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  rw [mem_bot,commutatorElement_eq_one_iff_mul_comm]
  have hx' : x = Wr.light x.left := Wr.ext rfl (MonoidHom.mem_ker.mp (sub hx))
  have hy' : y = Wr.light y.left := Wr.ext rfl (MonoidHom.mem_ker.mp (sub hy))
  conv => lhs; rw [hx',hy',← Wr.light_add,add_comm]
  conv => rhs; rw [hx',hy',← Wr.light_add]

end
end IU1077
