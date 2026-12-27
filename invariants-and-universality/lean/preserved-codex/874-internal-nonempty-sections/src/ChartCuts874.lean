import ChartOrd874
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
open IU862.Native.Bridge IU822Internal.DiagProb
open IU.SmallTests.DMeasure
variable {s v r : B.obj}


open IU892Transfer (native)
local notation "RZ" => native (sm_zf z) (sm_omega z)
include z

omit z in
theorem code_rat : fraction x y ↔ IU.SmallTests.RatCode x y B.omega := by
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨nat_iff.mp a,nat_iff.mp b,?_⟩
    exact Classical.byContradiction fun t => c (fun i m => t ⟨i,m⟩)
  · rintro ⟨a,b,i,p⟩
    exact ⟨nat_iff.mpr a,nat_iff.mpr b,fun e => e i p⟩

omit z in
theorem code_cell (m : unitCut v) (h : IU.SmallTests.Get v x y) :
    fraction x y ∧ B.mem x y := by
  obtain ⟨a,b,k,p,t⟩ := m.1 _ (sm_get.mp h)
  obtain ⟨rfl,rfl⟩ := op_inj (M:=B) (ordered_iff.mp k)
  exact ⟨p,t⟩

theorem ratio_any {a b : B.obj} (p : fraction x y) (q : fraction a b) :
    ratioLT x y a b ↔ IU.SmallTests.RatLess x y a b :=
  ratio_read z ⟨x,nat_iff.mp p.1⟩ ⟨y,nat_iff.mp p.2.1⟩
    ⟨a,nat_iff.mp q.1⟩ ⟨b,nat_iff.mp q.2.1⟩

theorem sm_unit (m : unitCut v) : IU.SmallTests.UnitCut v B.omega := by
  constructor
  · intro t h
    obtain ⟨a,b,k,p,q⟩ := m.1 t h
    exact ⟨a,b,code_rat.mp p,q,(ordered_iff.mp k).symm ▸ sm_order _ _⟩
  constructor
  · intro x y i j g h l
    have p := code_rat.mpr g
    have q := (code_cell m h).1
    exact sm_app.mp ((m.2 _ _ p).mpr ⟨i,j,q,sm_app.mpr h,(ratio_any z p q).mpr l⟩)
  · intro x y h
    have p := (code_cell m h).1
    obtain ⟨i,j,q,g,t⟩ := (m.2 _ _ p).mp (sm_app.mpr h)
    exact ⟨i,j,sm_app.mp g,(ratio_any z p q).mp t⟩

theorem code_sum (i j b : N B) :
    IU822Internal.add i.v j.v b.v ↔ IU.SmallTests.SumNat b.v i.v j.v := by
  rw [add_iff]
  constructor
  · intro e
    rw [e]
    have g := IU892Transfer.sum_write (sm_zf z) (sm_omega z) (ordN z i) (ordN z j)
    rw [← ord_plus] at g
    exact g
  · intro h
    have g := IU892Transfer.sum_read (sm_zf z) (sm_omega z) (ordN z b) (ordN z i) (ordN z j) h
    rw [← ord_plus] at g
    exact congrArg (N.v (M:=RZ)) g

#print axioms code_rat
#print axioms ratio_any
#print axioms sm_unit
#print axioms code_sum
end IU874.Link
