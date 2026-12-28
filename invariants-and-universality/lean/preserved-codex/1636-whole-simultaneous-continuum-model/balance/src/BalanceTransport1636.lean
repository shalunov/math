import BalanceEligible1636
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
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

variable {s : Letters G} {x y z : Seq G}

theorem Quad.eq {r t : Quad G} (a : r.x = t.x) (b : r.y = t.y)
    (c : r.u = t.u) (d : r.v = t.v) : r = t := by
  cases r
  cases t
  congr

theorem corners {S : V.obj} {f : V.obj → Point G}
    (a : ∀ i, V.mem i (coords V) → seen G S i = f i) (hi : V.mem i V.omegaTwo) :
    sectionAt G S i = ⟨f (slot V i V.empty V.empty),f (slot V i V.empty V.one),
      f (slot V i V.one V.empty),f (slot V i V.one V.one)⟩ := by
  have m := (two_tags V).1
  have n := (two_tags V).2.1
  exact Quad.eq (a _ (pair_mem hi (pair_mem m m))) (a _ (pair_mem hi (pair_mem m n)))
    (a _ (pair_mem hi (pair_mem n m))) (a _ (pair_mem hi (pair_mem n n)))

theorem stored (f : V.obj → Point G) (d : DG (singleC V) f) :
    ∃ S, V.Map S (coords V) G.carrier ∧ ∀ i, V.mem i (coords V) → seen G S i = f i := by
  obtain ⟨S,w,h⟩ := V.func (coords V) G.carrier (fun i => (f i).v) d (fun _ _ => (f _).mem)
  exact ⟨_,w,fun _ k => (congrArg (Point.read G) (h _ k)).trans (Point.read_v _)⟩

theorem Eligible.on_pair (h : Eligible s x) (u : Eqn s (sectionAt G A) (sectionAt G B)) :
    Null s (action s (sectionAt G A * (sectionAt G B)⁻¹) x) := by
  obtain ⟨S,_,c⟩ := stored (fun i => seen G A i * (seen G B i)⁻¹)
    ((seenDG (DF.const _ _) (DF.input V)).mul (seenDG (DF.const _ _) (DF.input V)).inv)
  have e (i) (a : V.mem i V.omegaTwo) :
      sectionAt G S i = (sectionAt G A * (sectionAt G B)⁻¹) i := corners c a
  have b := h S (Null.congr u (fun _ a => (e _ a).symm))
  exact b.congr (fun _ k => congrArg (fun p => Quad.act s.toCubic p _) (e _ k))

theorem Eligible.inv (h : Eligible s x) : Eligible s x⁻¹ := by
  intro T p
  apply (h T p).inv.congr
  intro i _
  exact Quad.eq (s.minus (sectionAt G T i).x (x i).x).symm
    (s.minus (sectionAt G T i).y (x i).y).symm
    (s.minus (sectionAt G T i).u (x i).u).symm
    (s.minus (sectionAt G T i).v (x i).v).symm

theorem Eligible.act (s : Letters G) (x y : Seq G) : Eligible s (action s x y) := by
  intro T p
  apply (Null.unit s).congr
  intro i h
  obtain ⟨a,b,c,d,_⟩ := p.1 _ h
  exact Quad.eq (a.2 _ (s.pair (x i).x (y i).x).1).symm (b.2 _ (s.pair (x i).y (y i).y).1).symm
    (c.2 _ (s.pair (x i).u (y i).u).1).symm (d.2 _ (s.pair (x i).v (y i).v).1).symm

theorem Eligible.scale {f : Point G → Point G} (h : Eligible s x) (a : Scalar s f) :
    Eligible s (fun i => (x i).map f) := by
  intro T p
  apply (a.null (h T p)).congr
  intro i _
  exact Quad.eq (a.mapsR (sectionAt G T i).x (x i).x).symm (a.mapsR (sectionAt G T i).y (x i).y).symm
    (a.mapsR (sectionAt G T i).u (x i).u).symm (a.mapsR (sectionAt G T i).v (x i).v).symm

end Balance
end Interval
end IU1636.Relative
