import IU891BudgetUnion
import IU891TimedReplay

/-! A one-way transfer for arbitrary internal subsets of the binary
    graph space, and its application at accepted random prefix nodes. -/
open IU823FO IU881
open IU862.Native.Bridge (bits encode)
open IU.SmallTests (MapTo OuterNull Step EmptySet)
open IU891.Ordered
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5400

theorem native_outer_null (M : Model.{u}) (μ : M.obj) (hm : IU822Internal.fairCoin μ)
    (b : M.obj) (sub : M.sub b (bits M))
    (h : Fair M (fun z => ¬ M.mem (encode z) b)) : OuterNull μ b (bits M) M.omega := by
  refine ⟨sub,fun d hd _ => ?_⟩
  let k : N M := ⟨d,hd⟩
  obtain ⟨U,hU,c,e⟩ := Budget.cover hm sub h k
  exact ⟨U,(1 : N M).v,hU,c,⟨M.empty,M.empty_spec,ReverseZF.succ_spec M _⟩,
    Budget.denominator (as_probability (graph_cantor M) hm.1) e⟩

variable {M : Model.{u}} {W : Word M} {i n : N M} {μ x B : M.obj}

theorem random_step (h : n ≤ W.n) (hi : i < n) (hx : MapTo x i.v (bits M))
    (tag : M.mem i.v W.tags) (ok : M.mem x (passed W n B)) (hm : IU822Internal.fairCoin μ) :
    Step (schedule W n μ) (passed W n B) x i.v (bits M) M.omega := by
  obtain ⟨a,m⟩ := (zf M).miss (passed W n B) x i.v (bits M)
  have ne : ¬ EmptySet μ := by
    obtain ⟨s,hs,g,_⟩ := as_probability (graph_cantor M) hm.1
    obtain ⟨_,p,_,hp⟩ := g.2.1 M.empty ((hs _).mpr (Budget.empty_borel M))
    exact fun e => e p hp
  exact ⟨μ,a,schedule_read.mpr ⟨hi,(ite_eq_left tag).symm⟩,m,.inr ⟨ne,
    native_outer_null M μ hm a (fun y hy => ((m y).mp hy).1)
      ((random_miss h hi hx tag m).mp ok)⟩⟩

end IU891.Timed
