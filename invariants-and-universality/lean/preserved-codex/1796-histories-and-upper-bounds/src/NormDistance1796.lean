import LengthTriangle1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {Q R f d x y b : M.obj}

def NormDistance (d b : M.obj) :=
  ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ∀ r : Radius M,
    r.small b x y ↔ M.mem (frac r) (M.app d (difference G x y))

theorem delta_mem (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    M.mem (difference G x y) G.carrier := product_mem G (inverse_mem G hx) hy

theorem cut_distance (h : CutNorm G Q R f d) : ∃ b, NormDistance G d b := by
  obtain ⟨A,p⟩ := M.cartesian G.carrier G.carrier
  obtain ⟨B,k⟩ := M.relate A Q (push G.inv (push G.mul (M.env d)))
    (fun a => ∃ x y i z u, a 0 = M.ordered x y ∧ M.atPair (a 2) x i ∧
      Mult M (a 3) i y z ∧ M.atPair (a 4) z u ∧ M.mem (a 1) u)
    (by unfold Mult; sets16410)
  change M.Rel A Q B (fun a r => ∃ x y i z u, a = M.ordered x y ∧ M.atPair G.inv x i ∧
    Mult M G.mul i y z ∧ M.atPair d z u ∧ M.mem r u) at k
  refine ⟨B,?_⟩
  intro x y hx hy r
  apply (k.2 _ _ (prod_hit p hx hy) (h.add.1.has r)).trans
  constructor
  · rintro ⟨_,_,i,z,u,e,j,l,v,w⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    have g : G.inverse x = i := map_at G.unary j
    subst i
    have t : difference G x y = z := (mult_iff G (inverse_mem G hx) hy).mp l
    subst z
    rw [map_at h.norm v]
    exact w
  · exact fun w => ⟨_,_,_,_,_,rfl,(G.unary.2 _ hx).2,
      (mult_iff G (inverse_mem G hx) hy).mpr rfl,(h.norm.2 _ (delta_mem G hx hy)).2,w⟩

theorem NormDistance.pre (h : CutNorm G Q R f d) (v : NormDistance G d b)
    (ab : Abelian G) : PreGauge G b := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y hx hy a r l p
    exact (v _ _ hx hy _).mpr ((h.cut G (delta_mem G hx hy)).upper a r l ((v _ _ hx hy _).mp p))
  · intro x hx a
    apply (v _ _ hx hx _).mpr
    unfold difference
    rw [(show G.prod (G.inverse x) x = G.id from (G.inv_law _ hx).1),h.zero]
    exact h.add.1.has a
  · intro x y hx hy r p
    apply (v _ _ hy hx _).mpr
    rw [← difference_inverse G hx hy,h.symm _ (delta_mem G hx hy)]
    exact (v _ _ hx hy _).mp p
  · intro x y z hx hy hz a r c m l j
    apply (v _ _ hx hz _).mpr
    rw [← difference_chain G hx hy hz]
    exact h.sum G (delta_mem G hx hy) (delta_mem G hy hz) m
      ((v _ _ hx hy _).mp l) ((v _ _ hy hz _).mp j)
  · intro a x y ha hx hy r
    rw [v _ _ hx hy,v _ _ (product_mem G ha hx) (product_mem G ha hy),difference_left G ha hx hy]
  · intro a ha r
    refine ⟨r,fun x hx p => ?_⟩
    unfold turn
    rw [ab _ _ (inverse_mem G ha) hx,assoc G hx (inverse_mem G ha) ha,
      (show G.prod (G.inverse a) a = G.id from (G.inv_law _ ha).1),
      (show G.prod x G.id = x from (G.unit_law _ hx).2)]
    exact p

theorem NormDistance.near (h : CutNorm G Q R f d) (v : NormDistance G d b)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    Near M b x y ↔ M.app d (difference G x y) = Q := by
  constructor
  · intro m
    refine M.laws.ext _ _ (fun t => ⟨(h.cut G (delta_mem G hx hy)).sub t,?_⟩)
    intro ht
    obtain ⟨a,rfl⟩ := (h.add.1 _).mp ht
    exact (v _ _ hx hy a).mp (m a)
  · intro l a
    apply (v _ _ hx hy _).mpr
    rw [l]
    exact h.add.1.has a

end IU1796.History
