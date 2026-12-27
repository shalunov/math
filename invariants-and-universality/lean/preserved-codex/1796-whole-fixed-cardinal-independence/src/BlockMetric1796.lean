import RowTopology1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {T U P W t : M.obj} {G H : GroupCode M}

/-- First countability comes from actual interiors, without assuming
    the sets defined by the non-strict counting bounds are open. -/
theorem row_metrizable (l : Blocks M T U P W) (g : PowerAlgebra G H W)
    (o : RowOpen M H.carrier T U t) : Metrizable H t := by
  have top := row_group_topology l g o
  refine ⟨top,?_,?_⟩
  · intro x y hx hy n
    obtain ⟨d,hd,q⟩ := separate_rows l (g.map _ hx) (g.map _ hy) n
    obtain ⟨b,hb,w⟩ := double_room hd
    obtain ⟨A,a,e,r⟩ := row_interior l g o hx hb
    obtain ⟨B,c,f,s⟩ := row_interior l g o hy hb
    exact ⟨_,_,a,c,e,f,fun _ v h => q (block_triangle l g w hx (top.subsets _ a _ v)
      hy (r _ v) (near_swap (s _ h)))⟩
  obtain ⟨p,q⟩ := M.relate M.omega t (push M.omega (push M.K (push T (push U (M.env H.id)))))
    (fun s => M.mem (s 6) (s 1) ∧ ∀ y, M.mem y (s 1) →
      Close M (s 2) (s 3) (s 4) (s 5) (s 0) (s 6) y)
    (by repeat first | apply dClose | apply D.atom | apply D.imp | apply D.every | apply D.both)
  change M.Rel M.omega t p (fun d V =>
    M.mem H.id V ∧ ∀ y, M.mem y V → NearRows M T U d H.id y) at q
  obtain ⟨f,m,h⟩ := ZFCModel.select q (fun _ h => row_interior l g o H.unit_mem h)
  obtain ⟨R,r⟩ := M.relate H.carrier M.omega (M.env f)
    (fun s => ∃ V, M.atPair (s 2) (s 1) V ∧ M.mem (s 0) V) (by sets16410)
  change M.Rel H.carrier M.omega R (fun x d => ∃ V, M.atPair f d V ∧ M.mem x V) at r
  refine ⟨R,?_⟩
  intro V hv v
  obtain ⟨d,hd,w⟩ := ((o _).mp hv).2 _ v
  have b := m.2 _ hd
  have e := h d hd
  refine ⟨_,_,hd,b.1,e.1,fun _ c => w _ (top.subsets _ b.1 _ c) (e.2 _ c),?_⟩
  intro x
  constructor
  · exact fun a => (r.2 _ _ (top.subsets _ b.1 _ a) hd).mpr ⟨_,b.2,a⟩
  intro a
  obtain ⟨y,z,hy,_,l⟩ := r.1 _ a
  obtain ⟨rfl,rfl⟩ := ordered_inj l
  obtain ⟨F,q',p'⟩ := (r.2 _ _ hy hd).mp a
  rw [map_at m q']
  exact p'

end IU1796.Lower
