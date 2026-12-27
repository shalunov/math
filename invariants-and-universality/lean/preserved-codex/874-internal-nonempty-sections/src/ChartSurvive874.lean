import ChartReturn874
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

variable {E D P K O a μ : B.obj}
open IU.SmallTests.DMeasure
include z

open IU892Transfer (native)
local notation "RZ" => native (sm_zf z) (sm_omega z)
variable {S Y' : B.obj}

theorem survive (r : Rows B I e k) (hc : maps B.toSets B.omega B.two C)
    (ck : Closed K C B.omega)
    (u : ∀ x, B.mem x U ↔ B.mem x Z ∧ ¬ B.mem (gather k I e B.omega B.omega x) K)
    (he : maps B.toSets n.v B.two E) (hx : maps B.toSets I E X)
    (l : IU874.Level B.toSets C I U n.v D X)
    (c : ∀ t, B.mem t H ↔ B.mem t X ∧ ¬ B.mem t D)
    (m : B.Map x (times k n).v B.two) (a : B.mem y K) (v : B.sub x y) :
    B.mem (spread k I e n.v x) H := by
  have b := (hc _).mp (ck.1 _ a)
  have f := (spread_value z r (allBlocks _) hc b).1
  refine (c _).mpr ⟨(hx _).mpr (spread_value z r (nBlocks z r.pos n) he m).1,?_⟩
  intro p
  have q := ((l.2 _).mp p).2 _ f ((word_cut z r hc he b m).mpr v)
  have j := ((u _).mp q).2
  rw [gather_spread z r (allBlocks _) hc b] at j
  exact j a

def payRows (k : N B) (I e g : B.obj) (n : N B) (t : B.obj) :=
  let p := read B g (gather k I e n.v (times k n).v t)
  B.ordered (spread k I e n.v (First B p)) (Second B p)

omit z in
theorem payRowsD (k : N B) (I e g : B.obj) (n : N B) :
    V (base B) (payRows k I e g n) := by
  have i := (V.const g).rd (dgather k I e n.v (times k n).v (V.root B))
  exact (dspread k I e n.v (vFirst i)).ord (vSecond i)

theorem payRowsAt (r : Rows B I e k) (he : maps B.toSets n.v B.two E)
    (hx : maps B.toSets I E X) (hu : maps B.toSets (times k n).v B.two Y')
    (m : B.Map g Y' W) (a : B.mem x X)
    (q : B.app g (gather k I e n.v (times k n).v x) = B.ordered y T) :
    payRows k I e g n x = B.ordered (spread k I e n.v y) T := by
  have p := (hu _).mpr (gather_value z r (nBlocks z r.pos n) he ((hx _).mp a)).1
  unfold payRows
  rw [on_map z m p,q]
  simp only [first_ord,second_ord]

#print axioms survive
#print axioms payRowsD
#print axioms payRowsAt
end IU874.Link
