import RelayShortCopyTupleTestNative
import RelayFactorElementaryNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

theorem elementary_rank_restriction
    {κ η H J A f : M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (h' : Inaccessible M η) (v' : levels M η J)
    (e : Elementary M (M.app H κ) (M.app J η) f)
    (aX : M.mem A (M.app H κ))
    (fix : ∀ n, M.mem n M.omega → M.app f n = n) :
    ∃ g, Elementary M A (M.app f A) g ∧
      ∀ a, M.mem a A → M.app g a = M.app f a := by
  let X := M.app H κ
  let Y := M.app J η
  have tx := v.trans h.1.1 (at_top _ _)
  have ty := v'.trans h'.1.1 (at_top _ _)
  have wn := rank_omega_mem h v
  have wn' := rank_omega_mem h' v'
  have aY := (e.1.2 _ aX).1
  have tupleRank n C (nn : M.mem n M.omega) (cc : codes M n A C) : M.mem C X := by
    obtain ⟨P,p⟩ := M.cartesian n A
    have pr := limit_rank_product_object h v (tx _ wn _ nn) aX p
    refine rank_subset_mem v (rank_power_mem h v pr) ?_
    intro f ff
    have fm := (cc _).mp ff
    exact (M.laws.power_spec _ _).mpr (fun z zz => (p _).mpr ((LevyGraph.of_map fm).1 _ zz))
  have rangeAdm : Adm M (fun X z => ∀ x, M.mem x X → ∀ y, M.mem y X →
      graphIn M X (z 0) x y → M.mem y (z 1)) := by
    have g := graphIn_adm_wide M 16 0 3 4 (by decide) (by decide) (by decide)
    refine ((g.imp (Emb.member M 4 1)).all 4 |>.all 3).congr ?_
    intro X s
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  refine actual_factor_elementary e tx ty aX (fun _ h => h)
    (fun a aa => (e.mem_iff (tx _ aX _ aa) aX).mpr aa) (tx _ wn) fix ?_ ?_ ?_ ?_
  · intro n C nn cc
    exact rank_power_mem h v (tupleRank _ _ nn cc)
  · intro n C D i R nn cc rel
    obtain ⟨P,p⟩ := M.cartesian C A
    exact rank_subset_mem v (limit_rank_product_object h v (tupleRank _ _ nn cc) aX p)
      (fun z zz => (p _).mpr (rel.1 _ zz))
  · intro n R nn rr
    exact rank_map_mem h' v' (ty _ wn' _ nn) aY rr
  · intro n s R a nn sm rX rIn aY' sa
    have sY := rank_map_mem h' v' (ty _ wn' _ nn) aY sm
    have old : ∀ x, M.mem x X → ∀ y, M.mem y X →
        graphIn M X R x y → M.mem y A :=
      fun x xx y yy rr => rIn _ _ ((graphIn_iff tx rX xx yy).mp rr)
    have new := (e.transfer3 rangeAdm rX aX aX).mp old
    exact ⟨a,new _ sY _ aY' ((graphIn_iff ty (e.1.2 _ rX).1 sY aY').mpr sa),sa⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
