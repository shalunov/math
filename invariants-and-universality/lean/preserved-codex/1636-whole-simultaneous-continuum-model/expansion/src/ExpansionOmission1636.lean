import ExpansionClosure1636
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
namespace Expansion
open Multiplication Language
open IU16410 (Sets)
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

theorem generate_power (d : Equations.Ternary V μ) (c : Equations.Closed V K X μ)
    (b : V.AtMost K V.omegaTwo) (h : ∀ x, V.mem x A → V.Map x I X)
    (u : V.AtMost A V.omegaTwo) :
    ∃ Y, V.sub A Y ∧ (∀ x, V.mem x Y → V.Map x I X) ∧ V.AtMost Y V.omegaTwo ∧
      Equations.Closed V K Y (powers V I μ) := by
  obtain ⟨S,s⟩ := V.map_space I X
  have m : Equations.Closed V K S (powers V I μ) :=
    fun l hl => powerClosed (binary d l) (c l hl) s
  obtain ⟨Y,a,v,t,w⟩ := generate (internal d I) m b (fun _ x => (s _).mpr (h _ x)) u
  exact ⟨Y,a,fun _ x => (s _).mp (v _ x),t,w⟩

theorem omit_expansion (g : Guesses V D) (u : ScaleAt V T) (a : Ambient V U)
    (small : ¬ V.AtMost T U) (s : Seed V) (d : Equations.Ternary V μ)
    (c : Equations.Closed V K s.X μ) (b : V.AtMost K V.omegaTwo)
    (e : s.op = μ V.empty) (k : V.mem V.empty K) :
    ∃ Y, V.AtMost Y V.omegaTwo ∧ (∀ x, V.mem x Y → V.Map x (grid V) s.X) ∧
      V.mem (silent V (grid V) s.o) Y ∧ Equations.Closed V K Y (powers V (grid V) μ) ∧
      ∀ H, V.mem H U → ∀ f, ¬Embeds V Y (powers V (grid V) μ V.empty) H f := by
  by_contra no
  apply small
  apply (tasks V).bound g u (fun _ h => eight_low (a _ h).2) (fun _ h => excludes (a _ h).1)
  intro F
  let q := {s with F := F}
  obtain ⟨A,v,t,j⟩ := q.base
  obtain ⟨Y,l,m,p,w⟩ := generate_power d c b t j
  have z := v.mono l
  have eq : q.prod = powers V (grid V) μ V.empty := congrArg (powerOp V (grid V)) e
  obtain ⟨H,h,f,r⟩ : ∃ H, V.mem H U ∧ ∃ f, Embeds V Y q.prod H f := by
    by_contra bad
    rw [eq] at bad
    exact no ⟨Y,p,m,Seed.zero_mem (s:=q) z,w,fun _ h _ r => bad ⟨_,h,_,r⟩⟩
  exact ⟨H,h,q.send f,q.sendDF f (DF.input V),q.transfer z (by rw [eq];exact w _ k) r⟩

end Expansion
end Interval
end IU1636.Relative
