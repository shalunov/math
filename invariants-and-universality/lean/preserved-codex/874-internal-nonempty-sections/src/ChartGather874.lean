import ChartSpread874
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

def finder (k : N B) (I e T y d v : B.obj) :=
  ∃ a j, B.mem a I ∧ B.mem j T ∧ d = loc k e a j ∧ v = read B (read B y a) j

def gather (k : N B) (I e T L y : B.obj) :=
  InternalGraph B L (fun d => pick B.empty (finder k I e T y d))

theorem dpixel {y d : Γ → B.obj} (k : N B) (I e T : B.obj) (dy : V A y) (dd : V A d) :
    V A (fun t => pick B.empty (finder k I e T (y t) (d t))) := by
  apply V.pick (r:=fun t => finder k I e T (y t) (d t)) (V.const _)
  unfold finder
  apply D.ex
  apply D.ex
  have a := (V.last A.up).up
  have j := V.last A.up.up
  exact (a.mem (V.const _)).and <| (j.mem (V.const _)).and <|
    (dd.up.up.up.eq (dloc k e a j)).and <|
    (V.last A).up.up.eq ((dy.up.up.up.rd a).rd j)

theorem dgather {y : Γ → B.obj} (k : N B) (I e T L : B.obj) (dy : V A y) :
    V A (fun t => gather k I e T L (y t)) :=
  family L (dpixel k I e T dy.up (V.last _))

include z
theorem pixel_value (r : Rows B I e k) (b : Blocks B k T L) (hc : maps B.toSets T B.two C)
    (hy : B.Map y I C) (a j : B.obj) (p : B.mem a I) (q : B.mem j T) :
    pick B.empty (finder k I e T y (loc k e a j)) = B.app (B.app y a) j := by
  have hg : GraphOn B I y (B.app y) := fun _ =>
    ⟨hy.1 _,by rintro ⟨u,h,rfl⟩; exact (hy.2 _ h).2⟩
  have g : read B (read B y a) j = B.app (B.app y a) j := by
    rw [at_read hg p,at_read (bit_graph ((hc _).mp (hy.2 _ p).1)) q]
  apply pick_spec (p:=finder k I e T y (loc k e a j)) ⟨a,j,p,q,rfl,g.symm⟩
  rintro v ⟨u,i,m,n,l,rfl⟩
  obtain ⟨rfl,rfl⟩ := loc_unique z r b p q m n l
  exact g

theorem gather_value (r : Rows B I e k) (b : Blocks B k T L) (hc : maps B.toSets T B.two C)
    (hy : B.Map y I C) :
    B.Map (gather k I e T L y) L B.two ∧
    ∀ a, B.mem a I → ∀ j, B.mem j T →
      B.app (gather k I e T L y) (loc k e a j) = B.app (B.app y a) j := by
  have v (d) (m : B.mem d L) : B.mem (pick B.empty (finder k I e T y d)) B.two := by
    obtain ⟨a,j,p,q,rfl⟩ := loc_onto z r b m
    rw [pixel_value z r b hc hy a j p q]
    exact (((hc _).mp (hy.2 _ p).1).2 _ q).1
  obtain ⟨f,g⟩ := table z L B.two (dpixel k I e T (V.const y) (V.root B)) v
  exact ⟨f,fun a p j q => (g _ (loc_in z r b p q)).trans (pixel_value z r b hc hy a j p q)⟩

#print axioms dgather
#print axioms pixel_value
#print axioms gather_value
end IU874.Link
