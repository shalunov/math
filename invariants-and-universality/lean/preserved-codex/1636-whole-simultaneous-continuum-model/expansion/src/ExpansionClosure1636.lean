import IntervalRelative1636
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

open IU16410.Construct (small_closure image_iff step)

/-- Store a symbol and its left operand as a pair, then evaluate it on
the right operand. Intersecting with X discharges all extraneous terms. -/
theorem generate (d : Equations.Ternary V μ) (c : Equations.Closed V K X μ)
    (b : V.AtMost K V.omegaTwo) (a : V.sub A X) (u : V.AtMost A V.omegaTwo) :
    ∃ Y, V.sub A Y ∧ V.sub Y X ∧ V.AtMost Y V.omegaTwo ∧ Equations.Closed V K Y μ := by
  let S := join V K (join V X (cross V K X))
  let g := fun t y => μ (π₀ V t) (π₁ V t) y
  have f : Binary V V.ordered := by intro _ _ _ _ p q; exact p.ordered q
  have v : Binary V g := by
    intro _ _ _ _ p q
    exact d (fieldDF _ false p) (fieldDF _ true p) q
  have low : V.sub X S := fun _ h => (join_iff V _ _ _).mpr (.inr ((join_iff V _ _ _).mpr (.inl h)))
  have ini : V.sub (join V K A) S := by
    intro x h
    rcases (join_iff V _ _ _).mp h with t|t
    · exact (join_iff V _ _ _).mpr (.inl t)
    exact low _ (a _ t)
  obtain ⟨R,_,i,w,k⟩ := small_closure f v ini (inf_two V) (join_bound (inf_two V) b u)
  obtain ⟨Y,r⟩ := V.defineSet X (fun x => V.mem x R) (by cells1634)
  refine ⟨Y,fun _ h => (r _).mpr ⟨a _ h,i _ ((join_iff V _ _ _).mpr (.inr h))⟩,
    fun _ h => ((r _).mp h).1,IU16410.ZFCModel.trans (sub_bound (fun _ h => ((r _).mp h).2)) k,?_⟩
  intro l hl x y hx hy
  obtain ⟨p,q⟩ := (r x).mp hx
  obtain ⟨s,t⟩ := (r y).mp hy
  have u : V.mem (V.ordered l x) R := by
    apply w
    rw [step,join_iff,join_iff]
    have j : V.mem (V.ordered l x) S :=
      (join_iff V _ _ _).mpr (.inr ((join_iff V _ _ _).mpr (.inr (pair_mem hl p))))
    exact .inr (.inl ((image_iff f _).mpr ⟨j,l,x,i _ ((join_iff V _ _ _).mpr (.inl hl)),q,rfl⟩))
  have m := c _ hl p s
  refine (r _).mpr ⟨m,w _ ?_⟩
  rw [step,join_iff,join_iff]
  exact .inr (.inr ((image_iff v _).mpr ⟨low _ m,_,_,u,t,by unfold g;rw [π₀_pair,π₁_pair]⟩))

def powers (V : ZFCModel.{0}) (I : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) (k : V.obj) :=
  powerOp V I (μ k)

theorem binary (d : Equations.Ternary V μ) (k : V.obj) : Binary V (μ k) := by
  intro _ _ _ _ a b
  exact d (DF.const _ _) a b

theorem internal (d : Equations.Ternary V μ) (I : V.obj) : Equations.Ternary V (powers V I μ) := by
  intro _ _ f g h a b c
  exact vectorsDF (φ:=fun z t => μ (f z) (V.ev (g z) t) (V.ev (h z) t))
    (fun z => opFn (binary d (f z)) _ _)
    (d a.up.up (b.up.up.ev (DF.here _)) (c.up.up.ev (DF.here _)))

end Expansion
end Interval
end IU1636.Relative
