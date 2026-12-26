import SubgroupHull16412

/-! The ambient object for the singleton history is the internal
symmetric group on K. Its multiplication and inversion are set graphs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {f g h A B C : M.obj}

structure Bij (N : ZFCModel.{u}) (f A B : N.obj) : Prop where
  map : N.Map f A B
  inj : N.InjOn f A
  onto : N.Onto f A B

theorem Bij.entry (q : Bij M f A B) {x} (hx : M.mem x A) : M.atPair f x (M.app f x) :=
  (q.map.2 _ hx).2

theorem Bij.mem (q : Bij M f A B) {x} (hx : M.mem x A) : M.mem (M.app f x) B :=
  (q.map.2 _ hx).1

theorem Bij.inv (q : Bij M f A B) : ∃ g, Bij M g B A ∧
    ∀ x, M.mem x A → M.app g (M.app f x) = x := by
  obtain ⟨g,a,b,c,p⟩ := inverse q.map q.inj q.onto
  exact ⟨g,⟨a,b,c⟩,p⟩

theorem Bij.compose (q : Bij M f A B) (p : Bij M g B C) :
    ∃ h, Bij M h A C ∧ ∀ x, M.mem x A → M.app h x = M.app g (M.app f x) := by
  obtain ⟨r,hr⟩ := M.relate A C (push f (M.env g))
    (fun s => ∃ y, M.atPair (s 2) (s 0) y ∧ M.atPair (s 3) y (s 1)) (by sets16410)
  obtain ⟨h,hh,e⟩ := select hr fun _ hx => ⟨_,p.mem (q.mem hx),_,q.entry hx,p.entry (q.mem hx)⟩
  have eq (x) (hx : M.mem x A) : M.app h x = M.app g (M.app f x) := by
    obtain ⟨y,hy,hz⟩ := e _ hx
    have ey : M.app f x = y := map_at q.map hy
    rw [ey]
    exact (map_at p.map hz).symm
  refine ⟨h,⟨hh,?_,?_⟩,eq⟩
  · intro x y hx hy he
    rw [eq _ hx,eq _ hy] at he
    exact q.inj _ _ hx hy (p.inj _ _ (q.mem hx) (q.mem hy) he)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := p.onto _ hz
    obtain ⟨x,hx,rfl⟩ := q.onto _ hy
    exact ⟨_,hx,eq _ hx⟩

structure Symmetric (P : GroupCode M) : Prop where
  perms : ∀ f, M.mem f P.carrier ↔ Bij M f M.K M.K
  unit : ∀ x, M.mem x M.K → M.app P.id x = x
  comp : ∀ f g x, M.mem f P.carrier → M.mem g P.carrier → M.mem x M.K →
    M.app (P.prod f g) x = M.app f (M.app g x)

theorem permutations (N : ZFCModel.{u}) : ∃ P : GroupCode N, Symmetric P := by
  obtain ⟨F,hF⟩ := N.map_space N.K N.K
  obtain ⟨A,hA⟩ := N.cut F (N.env N.K)
    (fun s => (N.Map (s 0) (s 1) (s 1) ∧ N.InjOn (s 0) (s 1)) ∧
      ∀ y, N.mem y (s 1) → ∃ x, N.atPair (s 0) x y)
    (by apply D.both; apply D.injection; sets16410)
  have spec (a) : N.mem a A ↔ Bij N a N.K N.K := by
    constructor
    · intro ha
      obtain ⟨_,⟨hf,hi⟩,h⟩ := (hA _).mp ha
      refine ⟨hf,hi,?_⟩
      intro y hy
      obtain ⟨x,hx⟩ := h _ hy
      exact ⟨x,(pair_domain hf hx).1,map_at hf hx⟩
    · intro h
      refine (hA _).mpr ⟨(hF _).mpr h.map,⟨h.map,h.inj⟩,?_⟩
      intro y hy
      obtain ⟨x,hx,rfl⟩ := h.onto _ hy
      exact ⟨x,h.entry hx⟩
  obtain ⟨e,he,id⟩ := identity_graph N N.K
  have hId : N.mem e A := (spec _).mpr ⟨he,
    fun _ _ hx hy eq => (id _ hx).trans (eq.trans (id _ hy).symm),
    fun x hx => ⟨x,hx,(id _ hx).symm⟩⟩
  obtain ⟨D,hD⟩ := N.cartesian A A
  obtain ⟨r,hr⟩ := N.relate D A (N.env N.K)
    (fun s => ∃ f g, s 0 = N.ordered f g ∧ ∀ x, N.mem x (s 2) →
      ∃ y z, N.atPair g x y ∧ N.atPair f y z ∧ N.atPair (s 1) x z) (by sets16410)
  obtain ⟨m,hm,p⟩ := select hr (by
    intro w hw
    obtain ⟨f,g,hf,hg,rfl⟩ := (hD _).mp hw
    have u := (spec _).mp hf
    have v := (spec _).mp hg
    obtain ⟨j,b,hj⟩ := v.compose u
    refine ⟨_,(spec _).mpr b,f,g,rfl,?_⟩
    intro x hx
    exact ⟨_,_,v.entry hx,u.entry (v.mem hx),Eq.mp (congrArg (N.atPair j x) (hj x hx)) (b.entry hx)⟩)
  have comp (f g x) (hf : N.mem f A) (hg : N.mem g A) (hx : N.mem x N.K) :
      N.app (N.productAt m f g) x = N.app f (N.app g x) := by
    obtain ⟨f',g',eq,h⟩ := p _ ((hD _).mpr ⟨_,_,hf,hg,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := N) eq
    obtain ⟨y,z,u,v,t⟩ := h _ hx
    have b := (spec _).mp (evaluate_mul (M := N) hD hm hf hg).1
    rw [map_at ((spec _).mp hg).map u,map_at ((spec _).mp hf).map v]
    exact map_at b.map t
  have cl {a b} (ha : N.mem a A) (hb : N.mem b A) :=
    (evaluate_mul (M := N) hD hm ha hb).1
  obtain ⟨s,hs⟩ := N.relate A A (N.env N.K)
    (fun t => ∀ x, N.mem x (t 2) → ∃ y, N.atPair (t 0) x y ∧ N.atPair (t 1) y x) (by sets16410)
  obtain ⟨v,hv,q⟩ := select hs (by
    intro f hf
    have b := (spec _).mp hf
    obtain ⟨g,c,a⟩ := b.inv
    refine ⟨_,(spec _).mpr c,?_⟩
    intro x hx
    exact ⟨_,b.entry hx,Eq.mp (congrArg (N.atPair g _) (a _ hx)) (c.entry (b.mem hx))⟩)
  have vi {a} (ha : N.mem a A) := (hv.2 _ ha).1
  have left {a x} (ha : N.mem a A) (hx : N.mem x N.K) : N.app (N.app v a) (N.app a x) = x := by
    obtain ⟨y,h,t⟩ := q _ ha _ hx
    rw [map_at ((spec _).mp ha).map h]
    exact map_at ((spec _).mp (vi ha)).map t
  have ext {a b} (ha : N.mem a A) (hb : N.mem b A) :=
    N.map_ext ((spec _).mp ha).map ((spec _).mp hb).map
  refine ⟨⟨A,m,e,v,hId,⟨D,hD,hm⟩,hv,?_,?_,?_⟩,spec,fun x hx => (id x hx).symm,comp⟩
  · intro a b c ha hb hc
    apply ext (cl (cl ha hb) hc) (cl ha (cl hb hc))
    intro x hx
    rw [comp _ _ _ (cl ha hb) hc hx,comp _ _ _ ha hb (((spec _).mp hc).mem hx),
      comp _ _ _ ha (cl hb hc) hx,comp _ _ _ hb hc hx]
  · intro a ha
    constructor
    · apply ext (cl hId ha) ha
      intro x hx
      rw [comp _ _ _ hId ha hx,← id _ (((spec _).mp ha).mem hx)]
    · apply ext (cl ha hId) ha
      intro x hx
      rw [comp _ _ _ ha hId hx,← id _ hx]
  · intro a ha
    constructor
    · apply ext (cl (vi ha) ha) hId
      intro x hx
      rw [comp _ _ _ (vi ha) ha hx,left ha hx,← id _ hx]
    · apply ext (cl ha (vi ha)) hId
      intro x hx
      rw [comp _ _ _ ha (vi ha) hx,← id _ hx]
      obtain ⟨z,hz,rfl⟩ := ((spec _).mp ha).onto _ hx
      rw [left ha hz]

end IU16410.Spectrum
