import IU13BNativeNumericNORBook

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective
variable {M E : ZFCModel.{0}} (e : Inclusion M E)

private theorem nr_nat_old {u : E.obj} (h : E.mem u E.omega) :
    ∃ a, M.mem a M.omega ∧ e.j a = u :=
  (e.members _ _).mp (e.natural.symm ▸ h)

private theorem nr_pair_domain_up {q : M.obj} (p : Pairing M q) : Pairing E (e.j q) := by
  obtain ⟨P,prod,m,i⟩ := p
  unfold Pairing
  rw [← e.natural]
  exact ⟨e.j P,lift_product e prod,lift_map e m,lift_inj e m i⟩

theorem nr_read_image_iff {q S k i j : M.obj} (p : Pairing M q) :
    NRRead E (e.j q) (e.j S) (e.j k) (e.j i) (e.j j) ↔ NRRead M q S k i j := by
  constructor
  · rintro ⟨u,hu,a⟩
    obtain ⟨w,hw,rfl⟩ := (e.members _ _).mp hu
    obtain ⟨_,v,_,rfl,h,rfl,b⟩ := a
    rw [←e.ordered] at h
    obtain ⟨_,_,pm,_⟩ := nr_pair_domain_up e p
    have vN := (pair_domain pm h).2
    obtain ⟨V,_,rfl⟩ := nr_nat_old e vN
    rw [←e.ordered] at b
    exact ⟨w,hw,_,_,_,rfl,(e.graph _ _ _).mp h,rfl,(e.graph _ _ _).mp b⟩
  · rintro ⟨u,hu,_,v,_,rfl,g,rfl,h⟩
    exact ⟨e.j u,(e.mem _ _).mpr hu,_,e.j v,_,rfl,(e.ordered _ _ ▸ (e.graph _ _ _).mpr g),
      rfl,(e.ordered _ _ ▸ (e.graph _ _ _).mpr h)⟩

theorem nr_field_image_iff {A I L K B D z x k i j : M.obj} :
    NRField E (e.j A) (e.j I) (e.j L) (e.j K) (e.j B) (e.j D) (e.j z) (e.j x)
      (e.j k) (e.j i) (e.j j) ↔ NRField M A I L K B D z x k i j := by
  have node : NRNode E (e.j A) (e.j I) (e.j i) ↔ NRNode M A I i := by
    constructor
    · rintro ⟨a,ha,ai⟩
      obtain ⟨t,ht,rfl⟩ := (e.members _ _).mp ha
      exact ⟨t,ht,(e.graph _ _ _).mp ai⟩
    · rintro ⟨t,ht,ti⟩
      exact ⟨e.j t,(e.mem _ _).mpr ht,(e.graph _ _ _).mpr ti⟩
  have edge : NREdge E (e.j A) (e.j I) (e.j L) (e.j i) (e.j j) ↔ NREdge M A I L i j := by
    constructor
    · rintro ⟨a,b,ha,hb,ai,bj,l⟩
      obtain ⟨s,hs,rfl⟩ := (e.members _ _).mp ha
      obtain ⟨t,ht,rfl⟩ := (e.members _ _).mp hb
      exact ⟨s,t,hs,ht,(e.graph _ _ _).mp ai,(e.graph _ _ _).mp bj,(e.graph _ _ _).mp l⟩
    · rintro ⟨s,t,hs,ht,si,tj,l⟩
      exact ⟨e.j s,e.j t,(e.mem _ _).mpr hs,(e.mem _ _).mpr ht,
        (e.graph _ _ _).mpr si,(e.graph _ _ _).mpr tj,(e.graph _ _ _).mpr l⟩
  have key : NRKey E (e.j A) (e.j I) (e.j K) (e.j i) (e.j j) ↔ NRKey M A I K i j := by
    constructor
    · rintro ⟨a,ha,ai,l⟩
      obtain ⟨s,hs,rfl⟩ := (e.members _ _).mp ha
      exact ⟨s,hs,(e.graph _ _ _).mp ai,(e.graph _ _ _).mp l⟩
    · rintro ⟨s,hs,si,l⟩
      exact ⟨e.j s,(e.mem _ _).mpr hs,(e.graph _ _ _).mpr si,(e.graph _ _ _).mpr l⟩
  have eq (a b : M.obj) : e.j a = e.j b ↔ a = b := ⟨e.inj _ _,congrArg e.j⟩
  unfold NRField
  simp only [← e.zero,show E.one = e.j M.one from (e.succ _).trans (congrArg E.succ e.zero) |>.symm,
    show E.two = e.j M.two from by
      change E.succ (E.succ E.empty) = e.j (M.succ (M.succ M.empty))
      rw [e.succ,e.succ,e.zero],←e.succ,
    eq,node,edge,key,e.graph]

/-- The identical one-real book has the identical structural meaning in
the receiving model. All queried code addresses are model naturals. -/
theorem native_numeric_nor_book_up {q S A I L K B D z x : M.obj}
    (p : Pairing M q) (book : NRBook M q S A I L K B D z x) :
    NRBook E (e.j q) (e.j S) (e.j A) (e.j I) (e.j L) (e.j K)
      (e.j B) (e.j D) (e.j z) (e.j x) := by
  refine ⟨real_image e book.1,?_⟩
  intro k i j kn in' jn
  obtain ⟨K',hk,rfl⟩ := nr_nat_old e kn
  obtain ⟨I',hi,rfl⟩ := nr_nat_old e in'
  obtain ⟨J',hj,rfl⟩ := nr_nat_old e jn
  exact (nr_read_image_iff e p).trans ((book.2 _ _ _ hk hi hj).trans (nr_field_image_iff e).symm)

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate

