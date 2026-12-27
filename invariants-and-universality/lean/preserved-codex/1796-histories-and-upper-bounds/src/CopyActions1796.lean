import NormRoster1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G J : GroupCode M) {Q R f g w σ d i τ b : M.obj}

theorem copy_actions (h : Copy G J i) (s : Action G R σ) (n : M.Map d G.carrier R) :
    ∃ τ b, Action J R τ ∧ M.Map b J.carrier R ∧ LinearCopy G J R σ τ d b i := by
  obtain ⟨A,p⟩ := M.cartesian R J.carrier
  obtain ⟨F,c⟩ := M.relate A J.carrier (push i (M.env σ))
    (fun v => ∃ a u x y, v 0 = M.ordered a u ∧ M.atPair (v 2) x u ∧
      Mult M (v 3) a x y ∧ M.atPair (v 2) y (v 1)) (by unfold Mult; sets16410)
  change M.Rel A J.carrier F (fun t v => ∃ a u x y, t = M.ordered a u ∧ M.atPair i x u ∧
    Mult M σ a x y ∧ M.atPair i y v) at c
  obtain ⟨τ,m,e⟩ := ZFCModel.select c (fun t ht => by
    obtain ⟨a,u,ha,hu,rfl⟩ := (p _).mp ht
    obtain ⟨x,hx,rfl⟩ := h.onto _ hu
    have j := h.map.2 _ (s.mem G ha hx)
    exact ⟨_,j.1,a,_,x,_,rfl,(h.map.2 _ hx).2,(s.read G ha hx).mpr rfl,j.2⟩)
  obtain ⟨B,z⟩ := M.relate J.carrier R (push i (M.env d)) (fun v =>
    ∃ x, M.atPair (v 2) x (v 0) ∧ M.atPair (v 3) x (v 1)) (by sets16410)
  change M.Rel J.carrier R B (fun y l => ∃ x, M.atPair i x y ∧ M.atPair d x l) at z
  obtain ⟨b,l,v⟩ := ZFCModel.select z (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := h.onto _ hy
    exact ⟨_,(n.2 _ hx).1,x,(h.map.2 _ hx).2,(n.2 _ hx).2⟩)
  refine ⟨τ,b,⟨A,p,m⟩,l,⟨⟨h.map,h.unit,h.prod⟩,h.inj⟩,?_,?_⟩
  · intro a x ha hx
    obtain ⟨_,_,u,y,r,j,k,o⟩ := e _ (prod_hit p ha (h.map.2 _ hx).1)
    obtain ⟨rfl,rfl⟩ := ordered_inj r
    have eq := h.inj _ _ (pair_domain h.map j).1 hx (map_at h.map j)
    subst u
    obtain rfl := (s.read G ha hx).mp k
    exact map_at h.map o
  · intro x hx
    obtain ⟨u,j,k⟩ := v _ (h.map.2 _ hx).1
    have eq := h.inj _ _ (pair_domain h.map j).1 hx (map_at h.map j)
    subst u
    exact (map_at n k).symm

theorem copy_scalar_laws (h : Copy G J i) (n : NormSpace G Q R f g w σ d)
    (v : LinearCopy G J R σ τ d b i) : ScalarLaws J Q R f g w τ := by
  have s := n.action
  constructor
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := h.onto _ hu
    rw [← v.scalar _ _ n.coeff.zero hx,n.laws.zero _ hx,h.unit]
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := h.onto _ hu
    rw [← v.scalar _ _ n.coeff.one hx,n.laws.one _ hx]
  · intro a r u ha hr hu
    obtain ⟨x,hx,rfl⟩ := h.onto _ hu
    rw [← v.scalar _ _ (n.coeff.add.closed ha hr) hx,← v.scalar _ _ ha hx,
      ← v.scalar _ _ hr hx,n.laws.add _ _ _ ha hr hx,h.prod _ _ (s.mem G ha hx) (s.mem G hr hx)]
  · intro a r u ha hr hu
    obtain ⟨x,hx,rfl⟩ := h.onto _ hu
    rw [← v.scalar _ _ (n.coeff.times.closed ha hr) hx,← v.scalar _ _ hr hx,
      ← v.scalar _ _ ha (s.mem G hr hx),n.laws.mul _ _ _ ha hr hx]
  · intro a u z ha hu hz
    obtain ⟨x,hx,rfl⟩ := h.onto _ hu
    obtain ⟨y,hy,rfl⟩ := h.onto _ hz
    rw [← h.prod _ _ hx hy,← v.scalar _ _ ha (product_mem G hx hy),n.laws.dist _ _ _ ha hx hy,
      h.prod _ _ (s.mem G ha hx) (s.mem G ha hy),v.scalar _ _ ha hx,v.scalar _ _ ha hy]

end IU1796.History
