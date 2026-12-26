import IU862NativeRationalOuterApprox
import J821Open

/-! Simultaneous epsilon approximants selected by the model's genuine
internal AD real-choice rule on literal open codes. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5200000
set_option maxRecDepth 6100

def DecodeOpen (M : Model.{u}) (x : Real M) :=
  collect M fun y => M.mem y (IU882.C M) ∧ IU821FO.OpenAt x 0 (view M y)

variable {Γ : Type u} {C : Ctx M Γ}

theorem decodeOpen_spec (x : Real M) (y : M.obj) :
    M.mem y (DecodeOpen M x) ↔ M.mem y (IU882.C M) ∧ IU821FO.OpenAt x 0 (view M y) :=
  collect_spec _ (sep _ (IU821FO.openD (RV.const x) (Num.const 0) (RV.view (V.root M)))) _

theorem vDecodeOpen {x : Γ → Real M} (dx : RV C x) :
    V C (fun t => DecodeOpen M (x t)) := by
  apply V.spec (r:=fun t S => ∀ y, M.mem y S ↔ M.mem y (IU882.C M) ∧ IU821FO.OpenAt (x t) 0 (view M y))
  · apply D.all
    let y := V.last C.up
    exact (y.mem (V.last C).up).iff ((y.mem (V.const _)).and
      (IU821FO.openD dx.up.up (Num.const 0) (RV.view y)))
  · exact fun t S => ⟨fun h => M.ext _ _ fun y => (h y).trans (decodeOpen_spec _ y).symm,
      by rintro rfl; exact decodeOpen_spec _⟩

theorem decodeOpen_open (a : Real M) : ModelOpen M (DecodeOpen M a) := by
  refine ⟨fun x h => ((decodeOpen_spec a x).mp h).1,?_⟩
  intro x h
  have l := ((decodeOpen_spec a x.v).mp h).2
  rw [view_eq] at l
  obtain ⟨n,e⟩ := IU821FO.openO a 0 x l
  exact ⟨n,fun y r => (decodeOpen_spec a y.v).mpr ⟨(C_spec _).mpr ⟨y,rfl⟩,by rw [view_eq]; exact e y r⟩⟩

theorem open_has_code {E : M.obj} (o : ModelOpen M E) : ∃ a : Real M, DecodeOpen M a = E := by
  have H : IU821FO.Region M (fun r : Real M => M.mem r.v E) := fun r => r.v.mem (V.const _)
  obtain ⟨a,p⟩ := IU821FO.solo_open H o.2
  refine ⟨a,M.ext _ _ ?_⟩
  intro x
  exact (decodeOpen_spec a x).trans ⟨fun ⟨cx,q⟩ => by
    obtain ⟨r,rfl⟩ := (C_spec _).mp cx
    rw [view_eq] at q
    exact (p r).mp q,fun h => by
    have cx := o.1 _ h
    obtain ⟨r,rfl⟩ := (C_spec _).mp cx
    exact ⟨cx,by rw [view_eq]; exact (p r).mpr h⟩⟩

theorem vRationalCutRead {q : Γ → M.obj} (dq : V C q) :
    V C (fun t => RationalCut M (qRead M (q t))) := by
  apply V.spec (r:=fun t A => ∀ y, M.mem y A ↔
    M.mem y (PositiveQ M) ∧ QLt (qRead M y) (qRead M (q t)))
  · apply D.all
    let y := V.last C.up
    exact (y.mem (V.last C).up).iff ((y.mem (V.const _)).and (dObjQLt y dq.up.up))
  · exact fun t A => ⟨fun h => M.ext _ _ fun y => (h y).trans (rationalCut_spec _ y).symm,
      by rintro rfl; exact rationalCut_spec _⟩

def OpenWitness (M : Model.{u}) (v E H : M.obj) (n : N M) (x : Real M) :=
  M.sub (read M E n.v) (DecodeOpen M x) ∧
  M.sub (CanonicalOpenMass M v (DecodeOpen M x))
    (CutAdd M (OuterCandidate M v (read M E n.v)) (RationalCut M (qRead M (read M H n.v))))

theorem dOpenWitness (v E H : M.obj) {n : Γ → N M} {x : Γ → Real M}
    (dn : Num C n) (dx : RV C x) :
    D C (fun t => OpenWitness M v E H (n t) (x t)) := by
  let dec := vDecodeOpen dx
  let ev := (V.const E).rd dn.v
  let hw := (V.const H).rd dn.v
  exact (dSub ev dec).and (dSub (vNumericOpenMass (V.const v) dec)
    (vCutOp false (vOuterCandidate (V.const v) ev) (vRationalCutRead hw)))

def ChosenOpenBank (M : Model.{u}) (w : M.obj) :=
  InternalGraph M M.omega (fun k => DecodeOpen M (IU821FO.entry M w (asN M k)))

theorem chosenOpenBank_read (w : M.obj) (i : N M) :
    read M (ChosenOpenBank M w) i.v = DecodeOpen M (IU821FO.entry M w i) := by
  have g : GraphOn M M.omega (ChosenOpenBank M w)
      (fun k => DecodeOpen M (IU821FO.entry M w (asN M k))) :=
    internal_graph_spec (vDecodeOpen (IU821FO.entryD (V.const w) (Num.norm (V.root M))))
  rw [at_read g i.ok,asN_v]

theorem coded_open_approximants (ad : AD M) {v E H : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : Maps M M.omega (M.power (IU882.C M)) E) :
    ∃ U, ∀ n : N M, OpenAbove M (read M E n.v) (read M U n.v) ∧
      M.sub (CanonicalOpenMass M v (read M U n.v))
        (CutAdd M (OuterCandidate M v (read M E n.v))
          (RationalCut M (qRead M (read M H n.v)))) := by
  have ex (n : N M) : ∃ x : Real M, OpenWitness M v E H n x := by
    obtain ⟨U,c,k⟩ := outer_approach_open w ((M.power_spec _ _).mp (e.2 _ n.ok)) (qRead M (read M H n.v))
    obtain ⟨r,dr⟩ := open_has_code c.1
    exact ⟨r,by unfold OpenWitness; rw [dr]; exact ⟨c.2,k⟩⟩
  have d : IU821FO.ChoiceDef M (OpenWitness M v E H) := fun n x => dOpenWitness v E H n x
  obtain ⟨g,gp⟩ := IU821FO.real_choice ad d ex
  refine ⟨ChosenOpenBank M g,fun i => ?_⟩
  rw [chosenOpenBank_read]
  exact ⟨⟨decodeOpen_open _, (gp i).1⟩,(gp i).2⟩

end IU862.Native.Arithmetic
end
