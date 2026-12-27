import RowClarkson1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {s : ScalarSystem M} {o : Curve s} {c : AxisField s} {x y z W B F A d : M.obj}
variable {a b : MagnitudeCut s} {v u r : Vec s W}
variable {G : GroupCode M} {τ t : M.obj}

theorem row_size (h : RowSet c o W B A d) (cp : M.CountablePower M.K)
    (sw : M.AtMost W M.K) (sc : M.AtMost c.S M.K) : M.AtMost A M.K := by
  obtain ⟨C,p⟩ := M.cartesian W c.S
  obtain ⟨Y,l⟩ := M.cut (M.power C) (M.env M.omega)
    (fun w => M.AtMost (w 0) (w 1)) (by sets16410)
  change ∀ z, M.mem z Y ↔ M.mem z (M.power C) ∧ M.AtMost z M.omega at l
  have small := countable_family M.laws.K_spec.1 cp (countable_pair cp p sw sc)
    (S := Y) (fun _ e => ⟨(M.laws.power_spec _ _).mp ((l _).mp e).1,((l _).mp e).2⟩)
  obtain ⟨R,k⟩ := M.relate A Y (M.env c.group.id)
    (fun w => ∀ i a, M.atPair (w 1) i a ↔ M.atPair (w 0) i a ∧ a ≠ w 2) (by sets16410)
  change M.Rel A Y R (fun x z => ∀ i a, M.atPair z i a ↔ M.atPair x i a ∧ a ≠ c.group.id) at k
  refine ZFCModel.trans (disjoint_codes k ?_ ?_) small
  · intro x hx
    obtain ⟨v,j,_⟩ := h.read hx
    obtain ⟨D,⟨n,hn,eq⟩,t⟩ := v.fin
    obtain ⟨Z,z⟩ := M.cut x (M.env c.group.id)
      (fun w => ∃ i a, w 0 = M.ordered i a ∧ a ≠ w 1) (by sets16410)
    change ∀ y, M.mem y Z ↔ M.mem y x ∧ ∃ i a, y = M.ordered i a ∧ a ≠ c.group.id at z
    have read (y) (hy : M.mem y Z) : ∃ i, M.mem i W ∧ M.mem i D ∧ y = M.ordered i (M.app x i) := by
      obtain ⟨w,i,a,rfl,ne⟩ := (z _).mp hy
      have hi := (pair_domain j.map (x := i) (y := a) w).1
      obtain rfl := map_at j.map (x := i) (y := a) w
      exact ⟨i,hi,byContradiction (fun e => ne ((j.zero hi).mp
        ((v.get_eq hi).mpr (t _ hi e)))),rfl⟩
    have sub : M.sub Z C := by
      intro y hy
      obtain ⟨i,hi,_,rfl⟩ := read y hy
      exact prod_hit p hi (j.map.2 _ hi).1
    obtain ⟨T,q⟩ := M.relate Z D (M.env x)
      (fun w => ∃ a, M.atPair (w 2) (w 1) a ∧ w 0 = M.ordered (w 1) a) (by sets16410)
    change M.Rel Z D T (fun y i => ∃ a, M.atPair x i a ∧ y = M.ordered i a) at q
    have b : M.AtMost Z D := by
      apply disjoint_codes q
      · intro y hy
        obtain ⟨i,hi,u,rfl⟩ := read y hy
        exact ⟨i,u,_,(j.map.2 _ hi).2,rfl⟩
      rintro _ _ i _ _ _ ⟨a,u,rfl⟩ ⟨b,v,rfl⟩
      rw [← map_at j.map u,← map_at j.map v]
    refine ⟨Z,(l _).mpr ⟨(M.laws.power_spec _ _).mpr sub,ZFCModel.trans b
      (ZFCModel.trans (small_of_equinum eq) (sub_bound (M.omega_ord.1 _ hn)))⟩,?_⟩
    intro i a
    change M.mem (M.ordered i a) Z ↔ M.mem (M.ordered i a) x ∧ a ≠ c.group.id
    rw [z]
    constructor
    · rintro ⟨y,_,_,j',ne⟩
      exact ⟨y,(ordered_inj j').2.symm ▸ ne⟩
    exact fun w => ⟨w.1,_,_,rfl,w.2⟩
  intro x y z hx hy _ u v
  have g := h.map hx
  have j := h.map hy
  apply map_unique g j
  intro i hi
  by_cases t : M.app x i = c.group.id
  · by_cases w : M.app y i = c.group.id
    · exact t.trans w.symm
    exact ((u _ _ |>.mp ((v _ _).mpr ⟨(j.2 _ hi).2,w⟩)).2
      ((map_at g ((u _ _).mp ((v _ _).mpr ⟨(j.2 _ hi).2,w⟩)).1).symm.trans t)).elim
  exact (map_at j ((v _ _).mp ((u _ _).mpr ⟨(g.2 _ hi).2,t⟩)).1).symm

end IU1796.Lower
