import ChartGather874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

include z
theorem gather_spread (r : Rows B I e k) (b : Blocks B k T L) (hc : maps B.toSets T B.two C)
    (hx : B.Map x L B.two) : gather k I e T L (spread k I e T x) = x := by
  obtain ⟨p,q⟩ := spread_value z r b hc hx
  obtain ⟨s,t⟩ := gather_value z r b hc p
  apply z.mapext s hx
  intro d hd
  obtain ⟨a,j,u,v,rfl⟩ := loc_onto z r b hd
  exact (t a u j v).trans (q a u j v)

theorem spread_gather (r : Rows B I e k) (b : Blocks B k T L) (hc : maps B.toSets T B.two C)
    (hy : B.Map y I C) : spread k I e T (gather k I e T L y) = y := by
  obtain ⟨s,t⟩ := gather_value z r b hc hy
  obtain ⟨p,q⟩ := spread_value z r b hc s
  apply z.mapext p hy
  intro a u
  apply z.mapext ((hc _).mp (p.2 _ u).1) ((hc _).mp (hy.2 _ u).1)
  exact fun j v => (q a u j v).trans (t a u j v)

theorem reversible (r : Rows B I e k) (b : Blocks B k T L)
    (hc : maps B.toSets T B.two C) (hz : maps B.toSets I C Z) (hu : maps B.toSets L B.two U) :
    ∃ f g, B.Map f U Z ∧ B.Map g Z U ∧
      (∀ x, B.mem x U → B.app f x = spread k I e T x ∧ B.app g (B.app f x) = x) ∧
      (∀ y, B.mem y Z → B.app g y = gather k I e T L y ∧ B.app f (B.app g y) = y) := by
  obtain ⟨p,q⟩ := table z U Z (dspread k I e T (V.root B))
    (fun _ h => (hz _).mpr (spread_value z r b hc ((hu _).mp h)).1)
  obtain ⟨s,t⟩ := table z Z U (dgather k I e T L (V.root B))
    (fun _ h => (hu _).mpr (gather_value z r b hc ((hz _).mp h)).1)
  refine ⟨_,_,p,s,?_,?_⟩
  · intro x m
    refine ⟨q _ m,?_⟩
    rw [t _ (p.2 _ m).1,q _ m]
    exact gather_spread z r b hc ((hu _).mp m)
  · intro y m
    refine ⟨t _ m,?_⟩
    rw [q _ (s.2 _ m).1,t _ m]
    exact spread_gather z r b hc ((hz _).mp m)

theorem full_chart (r : Rows B I e k) (hc : maps B.toSets B.omega B.two C)
    (hz : maps B.toSets I C Z) :
    ∃ f g, B.Map f C Z ∧ B.Map g Z C ∧
      (∀ x, B.mem x C → B.app f x = spread k I e B.omega x ∧ B.app g (B.app f x) = x) ∧
      (∀ y, B.mem y Z → B.app g y = gather k I e B.omega B.omega y ∧ B.app f (B.app g y) = y) :=
  reversible z r (allBlocks _) hc hz hc

theorem word_chart (r : Rows B I e k) (n : N B) (hc : maps B.toSets n.v B.two C)
    (hz : maps B.toSets I C Z) (hu : maps B.toSets (times k n).v B.two U) :
    ∃ f g, B.Map f U Z ∧ B.Map g Z U ∧
      (∀ x, B.mem x U → B.app f x = spread k I e n.v x ∧ B.app g (B.app f x) = x) ∧
      (∀ y, B.mem y Z → B.app g y = gather k I e n.v (times k n).v y ∧ B.app f (B.app g y) = y) :=
  reversible z r (nBlocks z r.pos _) hc hz hu

#print axioms gather_spread
#print axioms spread_gather
#print axioms reversible
#print axioms full_chart
#print axioms word_chart
end IU874.Link
