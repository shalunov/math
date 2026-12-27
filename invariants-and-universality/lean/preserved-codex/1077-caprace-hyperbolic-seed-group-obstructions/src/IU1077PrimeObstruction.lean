import IU1077PrimeCentralizer
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Function Subgroup
variable (P : Parameters)

/-- The group in the two-generator Hopf construction maps back to
the original universal perfect cover. The image of that cover in the
Hopf construction is precisely the derived subgroup. -/
theorem hopf_model [Group.IsPerfect P.GroupAtInfinity] :
    ∃ j : Cover.U P.GroupAtInfinity →* P.Ext,
      P.out.comp j = Cover.π P.GroupAtInfinity ∧ Injective j ∧
      j.range = _root_.commutator P.Ext := by
  obtain ⟨j,hj,_⟩ := Cover.universal P.out (proj_onto P.limitMap (QuotientGroup.mk'_surjective _))
    (central P.limitMap)
  obtain ⟨g,hg⟩ := lift_back P.limitMap
  have e : g.comp j = MonoidHom.id _ := by
    apply (Cover.universal (Cover.π P.GroupAtInfinity) Cover.onto Cover.central).unique
    · rw [← MonoidHom.comp_assoc,hg]; exact hj
    rfl
  have inv := on_derived P.out (central P.limitMap) (j.comp g)
    (by rw [← MonoidHom.comp_assoc,hj]; exact hg)
  have := Cover.perfect (J := P.GroupAtInfinity)
  refine ⟨j,hj,fun x y h => ?_,le_antisymm ?_ ?_⟩
  · exact (DFunLike.congr_fun e x).symm.trans ((congrArg g h).trans (DFunLike.congr_fun e y))
  · rintro _ ⟨u,rfl⟩
    have w : _root_.commutator (Cover.U P.GroupAtInfinity) ≤
        (_root_.commutator P.Ext).comap j := by
      apply commutator_le.mpr
      intro a _ b _
      rw [mem_comap,map_commutatorElement]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
    exact w Group.IsPerfect.mem_commutator
  intro u hu
  exact ⟨g u,inv u hu⟩

theorem cover_free [Group.IsPerfect P.GroupAtInfinity]
    (hr : Injective (read P.relator)) {u : Cover.U P.GroupAtInfinity}
    (h : IsOfFinOrder u) : u = 1 := by
  obtain ⟨j,_,inj,_⟩ := P.hopf_model
  exact inj ((P.no_relator_torsion hr (j.isOfFinOrder h)).trans (map_one j).symm)

/-- A remaining obstruction to the subgroup conclusion must already
appear in an infinite two-generator subgroup with a long independent
generator. Both cyclic factors have prime order. -/
def long_pair : Prop :=
  ∃ (k : ℕ) (A w : Word), A ∈ periods (P.q k) (k+1) ∧
    let a := value P.limitMap A
    let b := value P.limitMap w
    let H := closure ({a,b} : Set P.GroupAtInfinity)
    a ≠ 1 ∧ ¬ Commute a b ∧ H ≠ ⊤ ∧ Infinite H ∧
      (∀ u : Word, value P.limitMap u ∈ H → value P.limitMap u ∉ zpowers a →
        P.d * A.length < u.length) ∧
      (∀ u : Word, value P.limitMap u ∈ H → value P.limitMap u ∉ zpowers a →
        w.length ≤ u.length) ∧
      (∀ z ∈ zpowers a, z ≠ 1 → b*z*b⁻¹ ∉ zpowers a)

theorem long_pair_of_failure (hr : Injective (read P.relator))
    {K : Subgroup P.GroupAtInfinity} (hb : K ≠ ⊥) (ht : K ≠ ⊤)
    (hs : Nat.card K ≠ P.p.val) : P.long_pair := by
  obtain ⟨x,k,A,ha,hn,hm,hw,hl⟩ := P.subgroup_gap K hb ht hs
  let a := value P.limitMap A
  let L := P.relocate K x
  have ex : ∃ n, ∃ w : Word, value P.limitMap w ∈ L ∧ value P.limitMap w ∉ zpowers a ∧
      w.length = n := by
    obtain ⟨w,h,h'⟩ := hw
    exact ⟨_,w,h,h',rfl⟩
  obtain ⟨w,hb',outw,we⟩ := Nat.find_spec ex
  let b := value P.limitMap w
  let H := closure ({a,b} : Set P.GroupAtInfinity)
  have h₁ : a ∈ H := subset_closure (Set.mem_insert _ _)
  have h₂ : b ∈ H := subset_closure (Set.mem_insert_of_mem _ rfl)
  have le : H ≤ L := (closure_le _).mpr (Set.insert_subset hm (Set.singleton_subset_iff.mpr hb'))
  have hp : H ≠ ⊤ := fun he => P.relocate_proper ht x (top_unique (he.ge.trans le))
  have hc : ¬ Commute a b := fun h => outw (P.prime_centralizer hr hn h)
  refine ⟨k,A,w,ha,hn,hc,hp,⟨?_⟩,?_,?_,?_⟩
  · intro hf
    have ne : H ≠ ⊥ := fun e => hn (mem_bot.mp (e ▸ h₁))
    obtain ⟨g,_,_,e,_⟩ := P.finite_prime hr ne
    rw [e] at h₁ h₂
    obtain ⟨m,em⟩ := h₁
    obtain ⟨n,en⟩ := h₂
    exact hc (by rw [← em,← en]; exact ((Commute.refl _).zpow_left _).zpow_right _)
  · intro u hu hu'
    rw [ha.1.1]
    exact hl u (le hu) hu'
  · intro u hu hu'
    rw [we]
    exact Nat.find_min' ex ⟨u,le hu,hu',rfl⟩
  intro z hz nz e
  obtain ⟨m,rfl⟩ := hz
  have recov := P.power_recovers nz
  apply outw
  rw [← recov]
  exact P.period_normalizer hr nz (by rw [recov]; exact e)

end
end IU1077.Graded.Parameters
