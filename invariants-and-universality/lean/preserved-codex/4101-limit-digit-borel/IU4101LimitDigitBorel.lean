import IU4101LimitRungClasses

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101NumericBorel
open IU4101CircuitExtension IU4101MaskEqualityCircuit IU4101FiniteBasis IU4101SignedBasis
open IU4101BottomBoard IU4101RawNameCircuit IU4101LimitLocation IU4102.Native Classical
noncomputable section
namespace IU4101LimitDigitBorel
universe u
variable {M : Model.{u}} {C R : M.obj}
set_option maxHeartbeats 21000000
set_option maxRecDepth 10500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def digit (u D : M.obj) (q : N M) :=
  read M (rawPath u D (lo (lo q))) (hi (lo q)).v = (hi q).v

theorem exact_raw_limit_test (P : RawPlan M) {u D : M.obj}
    (ua : M.mem u P.a) (lu : IU4102.lim u) (dx : M.mem D P.X) (q : N M) :
    RawTest D u (lo (lo q)).v (hi (lo q)).v (hi q).v ↔ digit u D q := by
  have db := (P.raw _).mp dx
  obtain ⟨d,ud⟩ := IU4103.total db.family ua
  have gd := db.limit u d ud lu
  obtain ⟨p,kp⟩ := IU4103.total gd (lo (lo q)).ok
  have gp := (IU4103.typed gd kp).2
  unfold digit rawPath
  rw [read_old db.family ud,read_old gd kp]
  exact (rawTestDigit db ud gd kp (.inr lu)).trans
    ⟨read_old gp,fun e => e ▸ legal_read_old gp (hi (lo q)).ok⟩

def negWord (P : RawPlan M) (u : M.obj) (q : N M) :=
  singleWord (negativeCode (coordOf P u (lo (lo q)) (hi (lo q)) (hi q)))

/-- One actual founded Borel family of all exact natural digits of all
    raw branch slots at a fixed nonzero limit. Unlike a finite-rank
    mask test, it tests the actual original value at every model index. -/
theorem actual_limit_digits (P : RawPlan M) (basis : Refined P C R)
    {u : M.obj} (ua : M.mem u P.a) (lu : IU4102.lim u) :
    Presented R P.X (digit u) := by
  let bad (q a : N M) := a = negWord P u q
  have dbad : NumRel bad := by
    intro Γ A q a dq da
    have c := coord_of_code P u dq.lo.lo dq.lo.hi dq.hi
    exact da.eq ((Num.const (1 : N M)).tab ((c.cp (Num.const 1)).s.up))
  obtain ⟨L,ml,well,ev⟩ := actual_negated_union_circuit R bad dbad
  refine ⟨M.empty,L,id,fun d => d,empty_matrix M,ml,well,fun x xX => ?_⟩
  obtain ⟨t,e,r⟩ := ev x
  refine ⟨t,e,fun q => (r q).trans ?_⟩
  have h₀ : (∃ a : N M, bad q a ∧ IU4102.row R a.v x) ↔ IU4102.row R (negWord P u q).v x := by
    exact ⟨fun ⟨a,h,e⟩ => h ▸ e,fun h => ⟨_,rfl,h⟩⟩
  have h₁ := (basis.single (coordOf P u (lo (lo q)) (hi (lo q)) (hi q)) x).2
  have h₂ := oldRow_test P (coord_of_read P ua (lo (lo q)) (hi (lo q)) (hi q)) x
  rw [h₀]
  unfold negWord
  rw [h₁,and_iff_right xX,h₂,and_iff_right xX,not_not]
  exact exact_raw_limit_test P ua lu xX q

end IU4101LimitDigitBorel
