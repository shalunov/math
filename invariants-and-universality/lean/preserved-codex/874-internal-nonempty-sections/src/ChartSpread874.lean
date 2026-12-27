import ChartRows874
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

def strand (k : N B) (e T x a : B.obj) := InternalGraph B T (fun j => read B x (loc k e a j))
def spread (k : N B) (I e T x : B.obj) := InternalGraph B I (strand k e T x)

theorem dstrand {a x : Γ → B.obj} (k : N B) (e T : B.obj)
    (dx : V A x) (da : V A a) : V A (fun t => strand k e T (x t) (a t)) :=
  family T (dx.up.rd (dloc k e da.up (V.last _)))

theorem dspread {x : Γ → B.obj} (k : N B) (I e T : B.obj) (dx : V A x) :
    V A (fun t => spread k I e T (x t)) :=
  family I (dstrand k e T dx.up (V.last _))

theorem bit_graph (hx : B.Map x L B.two) : GraphOn B L x (B.app x) := by
  intro v
  exact ⟨hx.1 _,by rintro ⟨a,h,rfl⟩; exact (hx.2 _ h).2⟩

include z
theorem strand_value (r : Rows B I e k) (b : Blocks B k T L)
    (hx : B.Map x L B.two) (a : B.mem y I) :
    B.Map (strand k e T x y) T B.two ∧
    ∀ j, B.mem j T → B.app (strand k e T x y) j = B.app x (loc k e y j) := by
  have v (j) (m : B.mem j T) : B.mem (read B x (loc k e y j)) B.two := by
    rw [at_read (bit_graph hx) (loc_in z r b a m)]
    exact (hx.2 _ (loc_in z r b a m)).1
  obtain ⟨p,q⟩ := table z T B.two ((V.const x).rd (dloc k e (V.const y) (V.root B))) v
  exact ⟨p,fun j m => (q j m).trans (at_read (bit_graph hx) (loc_in z r b a m))⟩

theorem spread_value (r : Rows B I e k) (b : Blocks B k T L)
    (hc : maps B.toSets T B.two C) (hx : B.Map x L B.two) :
    B.Map (spread k I e T x) I C ∧
    ∀ a, B.mem a I → ∀ j, B.mem j T →
      B.app (B.app (spread k I e T x) a) j = B.app x (loc k e a j) := by
  obtain ⟨p,q⟩ := table z I C (dstrand k e T (V.const x) (V.root B))
    (fun _ a => (hc _).mpr (strand_value z r b hx a).1)
  refine ⟨p,?_⟩
  intro a m
  unfold spread
  rw [q _ m]
  exact (strand_value z r b hx m).2

#print axioms spread_value
#print axioms dspread
end IU874.Link
