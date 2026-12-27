import ChartSurvive874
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

theorem survive_bound (r : Rows B I e k) (hc : maps B.toSets B.omega B.two C)
    (h : IU892Transfer.Fair (sm_zf z) (sm_omega z) μ C) (ck : Closed K C B.omega)
    (d : N RZ) (p : IU.SmallTests.PositiveAt μ K (1 : N RZ).v (IU821FO.pow d).v)
    (u : ∀ x, B.mem x U ↔ B.mem x Z ∧ ¬ B.mem (gather k I e B.omega B.omega x) K)
    (n : N B) (l : IU874.Level B.toSets C I U n.v D X)
    (c : ∀ t, B.mem t H ↔ B.mem t X ∧ ¬ B.mem t D)
    (prod : product B.toSets H (IU821FO.pow d).v S) : B.AtMost X S := by
  obtain ⟨E,he,hx⟩ := l.1
  obtain ⟨Y,v⟩ := z.maps_exists (times k n).v B.two
  obtain ⟨g,m,j,b⟩ := word_pay z hc h ck d p (times k n) v
  let t := gather k I e n.v (times k n).v
  have mp (x) (a : B.mem x X) : B.mem (t x) Y :=
    (v _).mpr (gather_value z r (nBlocks z r.pos n) he ((hx _).mp a)).1
  have val (x) (a : B.mem x X) : B.mem (payRows k I e g n x) S := by
    obtain ⟨w,i,y,o,q,yK,wsub,eq⟩ := b _ (mp x a)
    exact (prod _).mpr ⟨_,_,survive z r hc ck u he hx l c ((v _).mp o) yK wsub,q,
      payRowsAt z r he hx v m a eq⟩
  obtain ⟨f,a⟩ := table z X S (payRowsD k I e g n) val
  refine ⟨_,f,?_⟩
  intro x y s q e'
  obtain ⟨w,i,_,o,_,_,_,e1⟩ := b _ (mp x s)
  obtain ⟨w',i',_,o',_,_,_,e2⟩ := b _ (mp y q)
  rw [a _ s,a _ q,payRowsAt z r he hx v m s e1,payRowsAt z r he hx v m q e2] at e'
  obtain ⟨g1,g2⟩ := op_inj (M:=B) e'
  have e3 := congrArg t g1
  unfold t at e3
  rw [gather_spread z r (nBlocks z r.pos n) he ((v _).mp o),
      gather_spread z r (nBlocks z r.pos n) he ((v _).mp o')] at e3
  have l' : t x = t y := j _ _ (mp _ s) (mp _ q) (by rw [e1,e2,e3,g2])
  have z' := congrArg (spread k I e n.v) l'
  unfold t at z'
  rwa [spread_gather z r (nBlocks z r.pos n) he ((hx _).mp s),
       spread_gather z r (nBlocks z r.pos n) he ((hx _).mp q)] at z'

#print axioms survive_bound
end IU874.Link
