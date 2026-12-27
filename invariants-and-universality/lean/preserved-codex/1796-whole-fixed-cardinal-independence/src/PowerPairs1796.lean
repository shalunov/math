import DistinctPowers1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}

/-- The index set is the first period in the torsion case, and omega
    when the original element has infinite order. -/
structure Coupled (G H : GroupCode M) (x y F K D : M.obj) : Prop where
  left : Powers G x F
  right : Powers H y K
  sub : M.sub D M.omega
  init : M.mem M.empty D
  distinct : M.InjOn F D
  step : ∀ i, M.mem i D → ∃ j, M.mem j D ∧ M.app F j = G.prod (M.app F i) x ∧
    M.app K j = H.prod (M.app K i) y

theorem FirstReturn.couple (u : FirstReturn G x F p) (v : Powers H y K) (e : M.app K p = H.id) :
    Coupled G H x y F K p := by
  refine ⟨u.toPowers,v,M.omega_ord.1 _ u.nat,nat_pos u.nat u.nz,u.injective,?_⟩
  intro i hi
  have m := M.omega_ord.1 _ u.nat _ hi
  rcases step_le m u.nat hi with h|h
  · exact ⟨_,h,u.step _ m,v.step _ m⟩
  exact ⟨_,nat_pos u.nat u.nz,by rw [u.zero,← u.step _ m,h,u.ret],
    by rw [v.zero,← v.step _ m,h,e]⟩

theorem aperiodic_pair (u : Powers G x F) (n : x ≠ G.id)
    (inf : ∀ p, M.mem p M.omega → ¬ ReturnTime G p) (v : Powers H y K) :
    Coupled G H x y F K M.omega :=
  ⟨u,v,fun _ h => h,M.laws.infinity.1.1,
    u.inj (fun _ h => h) (fun _ h => M.omega_ord.1 _ h _ ((M.mem_succ _ _).mpr (.inr rfl)))
      (fun i hi e => byContradiction fun z => inf i hi ⟨z,x,F,n,u,e⟩),
    fun _ hi => ⟨_,M.laws.infinity.1.2 _ hi,u.step _ hi,v.step _ hi⟩⟩

def Paired (G H : GroupCode M) (F K D a b : M.obj) :=
  ∃ i j, M.mem i D ∧ M.mem j D ∧ G.prod a (M.app F i) = M.app F j ∧ H.prod b (M.app K i) = M.app K j

theorem Coupled.unit (c : Coupled G H x y F K D) : Paired G H F K D G.id H.id :=
  ⟨_,_,c.init,c.init,(G.unit_law _ (c.left.mem (c.sub _ c.init))).1,
    (H.unit_law _ (c.right.mem (c.sub _ c.init))).1⟩

theorem Coupled.reflect (c : Coupled G H x y F K D) (hb : M.mem b H.carrier)
    (h : Paired G H F K D G.id b) : b = H.id := by
  obtain ⟨i,j,hi,hj,e,f⟩ := h
  have r := c.distinct _ _ hi hj (((G.unit_law _ (c.left.mem (c.sub _ hi))).1).symm.trans e)
  subst j
  have m := c.right.mem (c.sub _ hi)
  rw [← drop_inverse H hb m,f]
  exact (H.inv_law _ m).2

theorem Powers.forward (u : Powers G x F) (ha : M.mem a G.carrier)
    (hi : M.mem i M.omega) : G.prod (G.prod a x) (M.app F i) =
      G.prod (G.prod a (M.app F i)) x := by
  rw [group_assoc G ha u.base (u.mem hi),← u.comm u.base rfl i hi,
    group_assoc G ha (u.mem hi) u.base]

theorem Powers.backward (u : Powers G x F) (ha : M.mem a G.carrier)
    (hi : M.mem i M.omega) : G.prod (G.prod a (G.inverse x)) (G.prod (M.app F i) x) =
      G.prod a (M.app F i) := by
  have g := u.mem hi
  rw [u.comm u.base rfl i hi,← group_assoc G (product_mem G ha (inverse_mem G u.base)) u.base g,
    group_assoc G ha (inverse_mem G u.base) u.base,
    show G.prod (G.inverse x) x = G.id from (G.inv_law _ u.base).1,
    show G.prod a G.id = a from (G.unit_law _ ha).2]

theorem Coupled.advance (c : Coupled G H x y F K D) (ha : M.mem a G.carrier) (hb : M.mem b H.carrier)
    (h : Paired G H F K D a b) : Paired G H F K D (G.prod a x) (H.prod b y) := by
  obtain ⟨i,j,hi,hj,e,f⟩ := h
  obtain ⟨r,hr,m,n⟩ := c.step j hj
  exact ⟨_,_,hi,hr,by rw [c.left.forward ha (c.sub _ hi),e,m],
    by rw [c.right.forward hb (c.sub _ hi),f,n]⟩

theorem Coupled.retreat (c : Coupled G H x y F K D) (ha : M.mem a G.carrier) (hb : M.mem b H.carrier)
    (h : Paired G H F K D a b) :
    Paired G H F K D (G.prod a (G.inverse x)) (H.prod b (H.inverse y)) := by
  obtain ⟨i,j,hi,hj,e,f⟩ := h
  obtain ⟨r,hr,m,n⟩ := c.step i hi
  exact ⟨_,_,hr,hj,by rw [m,c.left.backward ha (c.sub _ hi),e],
    by rw [n,c.right.backward hb (c.sub _ hi),f]⟩

end IU1796.Lower
