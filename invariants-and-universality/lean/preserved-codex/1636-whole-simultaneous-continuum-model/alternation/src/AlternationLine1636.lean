import BalanceModels1636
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
namespace Alternation
open Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

variable {s : Letters G} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
def pick (r : Quad G) (x : V.obj) : Point G :=
  if arg V x = V.empty then (if res V x = V.empty then r.x else r.y)
  else if res V x = V.empty then r.u else r.v

theorem pickDG {f : 𝒳 → V.obj} {r : 𝒳 → Quad G} (h : DF 𝒞 f) (p : DQ 𝒞 r) :
    DG 𝒞 (fun z => pick (r z) (f z)) := by
  have a := DP.eq (argDF V h.up) (DF.const _ V.empty)
  have b := DP.eq (resDF V h.up) (DF.const _ V.empty)
  exact choiceG a (choiceG b p.x p.y) (choiceG b p.u p.v)

structure Line (s : Letters G) where
  val : V.obj → Seq G
  df : ∀ {X : Type} {C : V.Ctx X} {f g}, DF C f → DF C g → DQ C (fun z => val (f z) (g z))
  ok : ∀ i, V.mem i V.omegaTwo → Eligible s (val i)

namespace Line
variable (l' : Line s)
abbrev atPoint (i t : V.obj) := pick (l'.val i (π₀ V t)) t
def row (i : V.obj) := vec V (coords V) (fun t => (l'.atPoint i t).v)
theorem atDF (i : V.obj) : InternalFn V (fun t => (l'.atPoint i t).v) := by
  intro _ _ _ d
  exact (pickDG d (l'.df (DF.const _ i) (fieldDF _ false d))).val

theorem rowDF : InternalFn V l'.row := by
  intro _ _ f d
  exact vectorsDF (φ:=fun z t => (l'.atPoint (f z) t).v) (fun _ => l'.atDF _)
    (pickDG (DF.here _) (l'.df d.up.up (fieldDF _ false (DF.here _)))).val

theorem value (i) (t : V.mem j V.omegaTwo) : sectionAt G (l'.row i) j = l'.val i j := by
  have e (w) (h : V.mem w (coords V)) : seen G (l'.row i) w = l'.atPoint i w :=
    (congrArg (Point.read G) (Interval.read (l'.atDF _) (fun _ _ => (l'.atPoint _ _).mem) h)).trans
      (Point.read_v _)
  rw [corners e t]
  have a := (two_tags V).2.2.symm
  simp only [atPoint,slot,pick,arg,res,π₀_pair,π₁_pair,ite_true,ite_eq_right a]

theorem legal (h : V.mem i V.omegaTwo) : Legal s (l'.row i) :=
  ⟨vector (l'.atDF i) fun _ _ => (l'.atPoint _ _).mem,
    (l'.ok i h).transfer (fun _ p => (l'.value i p).symm)⟩

end Line

theorem cover (l : List (Line s)) :
    ∃ A, (∀ r ∈ l, ∀ i, V.mem i V.omegaTwo → V.mem (r.row i) A) ∧
      (∀ x, V.mem x A → Legal s x) ∧ V.AtMost A V.omegaTwo := by
  induction l with
  | nil =>
    refine ⟨V.empty,by simp,fun _ p => (V.laws.empty_spec _ p).elim,?_⟩
    exact sub_bound (fun _ p => (V.laws.empty_spec _ p).elim)
  | cons r rs ih =>
    obtain ⟨B,m,g,b⟩ := ih
    obtain ⟨A,h,t⟩ := image_family r.rowDF V.omegaTwo
    refine ⟨join V A B,?_,?_,join_bound (inf_two V) t b⟩
    · intro w e i hi
      rw [join_iff]
      rcases List.mem_cons.mp e with rfl|p
      · exact .inl ((h _).mpr ⟨i,hi,rfl⟩)
      exact .inr (m _ p _ hi)
    intro x hx
    rcases (join_iff V _ _ _).mp hx with f|p
    · obtain ⟨i,t,rfl⟩ := (h _).mp f
      exact r.legal t
    exact g x p

end Alternation
end Interval
end IU1636.Relative
