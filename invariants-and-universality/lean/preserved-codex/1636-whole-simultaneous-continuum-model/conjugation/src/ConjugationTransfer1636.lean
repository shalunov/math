import ConjugationTasks1636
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

namespace Source
variable {G : GroupCode V} (s : Source G)

def send (f i : V.obj) := packet V
  (V.ev f (s.pLine.row i))
  (V.ev f (s.nLine.row i))
  (V.ev f (s.qLine.row i))
  (V.ev f (s.rLine.row i))
  (V.ev f (s.wLine.row i))
  (V.ev f (s.dLine.row i))
  (V.ev f (s.dLine.row i))
  (V.ev f (s.dLine.row i))

theorem sendDF (f : V.obj) : DF (singleC V) (s.send f) := by
  have l := DF.const (singleC V) f
  exact ((((l.ev (s.pLine.rowDF (DF.input V))).ordered (l.ev (s.nLine.rowDF (DF.input V)))).ordered ((l.ev (s.qLine.rowDF (DF.input V))).ordered (l.ev (s.rLine.rowDF (DF.input V))))).ordered (((l.ev (s.wLine.rowDF (DF.input V))).ordered (l.ev (s.dLine.rowDF (DF.input V)))).ordered ((l.ev (s.dLine.rowDF (DF.input V))).ordered (l.ev (s.dLine.rowDF (DF.input V))))))

theorem transport_test (c : Part G Y) (b : Embeds V Y (prod G) H f)
    (a : V.mem p Y) (l : V.mem n Y) (j : V.mem q Y) (d : V.mem r Y) (g : V.mem w Y)
    (h : Test (V:=V) (prod G) p n q r w) :
    Test (V:=V) (mul V H) (V.ev f p) (V.ev f n) (V.ev f q) (V.ev f r) (V.ev f w) := by
  have u := c.pm a g
  have t := c.pm u l
  unfold Test at h ⊢
  dsimp only at h ⊢
  rw [←b.hom a g,←b.hom u l,←b.hom t a,←b.hom t j,←b.hom t d,←b.hom j g,←b.hom d g]
  exact ⟨congrArg (V.ev f) h.1,congrArg (V.ev f) h.2.1,
    fun e => h.2.2 (ev_inj b.map b.inj (c.pm t d) (c.pm d g) e)⟩

theorem transfer (c : Part G Y) (h : s.Has Y) (b : Embeds V Y (prod G) H f) :
    (checks V).Seen H s.F (s.send f) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact packet_mem (ev_mem b.map (h.p _ hi))
      (ev_mem b.map (h.n _ hi))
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
      rw [←b.hom (h.p _ hi) (h.d _ hj),←b.hom (h.d _ hj) (h.p _ hi),first_eq c h hi hj ij g]
    intro g
    obtain ⟨u,v⟩ := second_eq c h hi hj ij g
    rw [←b.hom (h.q _ hj) (h.d _ hi),←b.hom (h.d _ hi) (h.r _ hj),
      ←b.hom (h.w _ hj) (h.d _ hi),←b.hom (h.d _ hi) (h.w _ hj),u,v]
    exact ⟨rfl,rfl⟩
  intro i j k hk jk ij u
  have hj := (inf_two V).1.1.1 _ hk _ jk
  have hi := (inf_two V).1.1.1 _ hj _ ij
  simp only [checks,send,packet,datum,P₀,Z₀,Z₁,W₀,U₀,hard,soft,arg,res,π₀_pair,π₁_pair]
  exact transport_test c b (h.p _ hi) (h.n _ hi) (h.q _ hj) (h.r _ hj) (h.w _ hk)
    (observe c h hk jk ij u)

end Source
end Conjugation
end Interval
end IU1636.Relative
