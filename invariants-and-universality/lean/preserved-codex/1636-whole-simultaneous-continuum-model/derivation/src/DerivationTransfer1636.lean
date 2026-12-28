import DerivationInto1636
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
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

namespace Source
variable {R' : Ring V} (s : Source R')
def send (f i : V.obj) := packet V
  (V.ev f (s.pLine.row i))
  (V.ev f (s.pLine.row i))
  (V.ev f (s.qLine.row i))
  (V.ev f (s.rLine.row i))
  (V.ev f (s.wLine.row i))
  (V.ev f (s.dLine.row i))
  (V.ev f (s.dLine.row i))
  (V.ev f (s.dLine.row i))

theorem sendDF (f : V.obj) : DF (singleC V) (s.send f) := by
  have l := DF.const (singleC V) f
  exact ((((l.ev (s.pLine.rowDF (DF.input V))).ordered (l.ev (s.pLine.rowDF (DF.input V)))).ordered ((l.ev (s.qLine.rowDF (DF.input V))).ordered (l.ev (s.rLine.rowDF (DF.input V))))).ordered (((l.ev (s.wLine.rowDF (DF.input V))).ordered (l.ev (s.dLine.rowDF (DF.input V)))).ordered ((l.ev (s.dLine.rowDF (DF.input V))).ordered (l.ev (s.dLine.rowDF (DF.input V))))))


theorem transfer (c : Across R' Y d ν) (h : s.Has Y) (b : Into V Y d H f (ν V.empty)) :
    (checks V).Seen H s.F (s.send f) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact packet_mem (ev_mem b.map (h.p _ hi))
      (ev_mem b.map (h.p _ hi))
      (ev_mem b.map (h.q _ hi))
      (ev_mem b.map (h.r _ hi))
      (ev_mem b.map (h.w _ hi))
      (ev_mem b.map (h.d _ hi))
      (ev_mem b.map (h.d _ hi))
      (ev_mem b.map (h.d _ hi))
  · intro i j hj ij
    have hi := (inf_two V).1.1.1 _ hj _ ij
    simp only [checks,send,packet,datum,P₀,c₀,Z₁,W₀,U₀,hard,soft,arg,res,π₀_pair,π₁_pair]
    constructor
    · intro g
      rw [←b.hom (h.d _ hj) (h.p _ hi),first_eq c h hi hj ij g]
      exact b.zero
    intro g
    obtain ⟨u,v⟩ := second_eq c h hi hj ij g
    rw [←b.hom (h.d _ hi) (h.q _ hj),←b.hom (h.d _ hi) (h.w _ hj),u,v]
    exact ⟨rfl,b.zero⟩
  intro i j k hk jk ij u
  have hj := (inf_two V).1.1.1 _ hk _ jk
  have hi := (inf_two V).1.1.1 _ hj _ ij
  simp only [checks,send,packet,datum,P₀,Z₁,W₀,U₀,hard,arg,res,π₀_pair,π₁_pair]
  obtain ⟨eq,ne⟩ := observe c h hk jk ij u
  rw [←b.hom (h.p _ hi) (h.w _ hk),←b.hom (h.q _ hj) (h.w _ hk),
    ←b.hom (h.r _ hj) (h.w _ hk),eq]
  exact ⟨rfl,fun e => ne (ev_inj b.map b.inj (c.mul (h.r _ hj) (h.w _ hk)) c.zero (e.trans b.zero.symm))⟩

end Source
end Derivation
end Interval
end IU1636.Relative
