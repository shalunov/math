import ConjugationTransfer1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Conjugation
open Multiplication Language
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

theorem generate_source (h : Failure V.toSets E) (F : V.obj) :
    ∃ G : GroupCode V, Models G E ∧ ∃ s : Source G, s.F = F := by
  obtain ⟨X,M,o,I,g,q,w,hq,hw,b⟩ := h
  let G := group g.1
  exact ⟨G,(book G).mp g,⟨⟨q,hq⟩,⟨w,hw⟩,F,fun e => b (congrArg Point.v e)⟩,rfl⟩

theorem as_group (a : Conjugation.Family V.toSets U) (h : V.mem H U) :
    ∃ G : GroupCode V, H = code G ∧ V.AtMost G.carrier V.omegaTwo := by
  obtain ⟨X,M,o,I,e,g,b⟩ := a _ h
  exact ⟨group g,e,b⟩

theorem lower (g : Guesses V D) (u : ScaleAt V T) (h : Failure V.toSets E)
    (a : Covers V.toSets E U) : V.AtMost T U := by
  apply (checks V).bound g u
  · intro H t
    obtain ⟨G,rfl,b⟩ := as_group a.1 t
    change V.AtMost (eight V (obj V (code G))) _
    rw [obj,code,π₀_pair]
    exact eight_low b
  · intro H t
    obtain ⟨G,rfl,_⟩ := as_group a.1 t
    exact excludes G
  intro F
  obtain ⟨G,h,s,rfl⟩ := generate_source h F
  obtain ⟨Y,b,c,j⟩ := s.part
  obtain ⟨M,I,w,d⟩ := c.written h
  obtain ⟨Z,N,t,m⟩ := a.2 _ _ _ _ w b
  obtain ⟨W,v,_⟩ := as_group a.1 t
  have e : Semi V (V.ordered Z N) := v.symm ▸ semi W
  obtain ⟨f,r⟩ := (d.hom e).mp (by rw [obj,π₀_pair,π₁_pair];exact m)
  exact ⟨_,t,s.send f,s.sendDF f,s.transfer c j r⟩

end Conjugation
end Interval
end IU1636.Relative
