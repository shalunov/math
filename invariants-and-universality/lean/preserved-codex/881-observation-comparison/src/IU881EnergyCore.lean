import IU881EnergyMarkov
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

def excessive (n j : N M) (z : Real M) :=
  M.mem z.v (energyDomain d) ∧ overEvery (costPath d n j) z

theorem energy_exception_code (n : N M) : tapeSequence M (excessive d n) := by
  intro Γ A i y u v
  apply D.and (v.v.mem (V.const _))
  apply D.allN
  apply D.exN
  have w := Num.norm (V.last A.up)
  have r : V A.up.up (fun t => riseRow (costPath d n (i t.1.1)) (y t.1.1)) :=
    vgraph (V.const M.omega)
      (costV d n u.up.up.up (cylD v.up.up.up (Num.norm (V.last A.up.up)))
      (observationV _ _ v.up.up.up))
  exact (qReadV (Num.norm (V.last A)).v).up.mem (vSumTo r w)

theorem energy_exception_null (ad : AD M) (n j : N M) :
    zeroEvent M d.μ (excessive d n j) := by
  have t := energy_domain d ad
  have c : RailBank M (costPath d n j) := cost_path_code d n j
  have p := cost_path_unit d ad n j
  have g := over_test c p
  have h : tapeSet M (excessive d n j) =
      TapeMeet M (energyDomain d) (tapeSet M (overEvery (costPath d n j))) := by
    apply event_congr (fun v => energy_exception_code d n (Num.const j) v) (borel_meet t.1 g.borel)
    intro z
    rw [tapeMeet_spec,tapeSet_real g.code]
    rfl
  unfold zeroEvent
  rw [h]
  exact ⟨borel_meet t.1 g.borel,over_null c p d.m.1 t.1 (total_energy_bound d ad n j)⟩

def energyExceptions (n : N M) (x : Real M) := ∃ j, excessive d n j x

theorem energy_exceptions_null (ad : AD M) (n : N M) : zeroEvent M d.μ (energyExceptions d n) :=
  null_ex d.m (energy_exception_code d n) (energy_exception_null d ad n)

def CutSummable (M : Model.{u}) (f : N M → M.obj) :=
  wordTable M (NumberCuts M) f ∧
  ∃ q : QPos M, M.sub (CountableCutSum M (wordGraph M f)) (RationalCut M q)

theorem cost_summable (ad : AD M) (n j : N M) (x : Real M) (u : M.mem x.v (energyDomain d))
    (w : ¬ energyExceptions d n x) : CutSummable M (fun k => costPath d n j k x) := by
  have r := path_row (J:=costPath d n j) (cost_path_code d n j) (cost_path_unit d ad n j) x
  refine ⟨r,?_⟩
  have y : ¬ overEvery (costPath d n j) x := fun h => w ⟨j,u,h⟩
  obtain ⟨i,t⟩ := not_forall.mp y
  refine ⟨qRead M i.v,rational_not_mem (countableCutSum_mem r.1) (fun v => t ?_)⟩
  exact (countableCutSum_has _ _).mp v

def fullEvent (M : Model.{u}) (μ X : M.obj) :=
  M.mem X (ActualBorel M) ∧ read M μ X = CutOne M

theorem full_meet_event (m : NativeFair M μ) (c : fullEvent M μ X) (p : fullEvent M μ Y) :
    fullEvent M μ (TapeMeet M X Y) :=
  ⟨borel_meet c.1 p.1,(conull_meet m c.1 p.1 p.2).symm.trans c.2⟩

theorem full_not_zero (m : NativeFair M μ) {J : Real M → Prop} (z : zeroEvent M μ J) :
    fullEvent M μ (ClopenDiff M (IU882.C M) (tapeSet M J)) := by
  have t := (actualBorel_sigma M).2.2.1 _ z.1
  have h := probability_complement_sum m.1 z.1
  rw [z.2,cutAdd_comm (numerical_zero M) (m.1.1.2 _ t),cut_add_zero (m.1.1.2 _ t)] at h
  exact ⟨t,h⟩

def posteriorCore (n : N M) :=
  TapeMeet M (TapeMeet M (energyDomain d) (goodInputs d))
    (TapeMeet M (flipCore d n)
      (TapeMeet M (ClopenDiff M (IU882.C M) (tapeSet M (flipExceptions d n)))
        (ClopenDiff M (IU882.C M) (tapeSet M (energyExceptions d n)))))

theorem data_readback (ad : AD M) : ∀ a, borelReadback (atWord d a) := by
  obtain ⟨μ,⟨m,v⟩,_⟩ := observation_borel_integral_readback ad d.e
  have e := native_fair_unique m d.m
  subst μ
  exact v

theorem posterior_core_full (ad : AD M) (n : N M) : fullEvent M d.μ (posteriorCore d n) :=
  full_meet_event d.m (full_meet_event d.m (energy_domain d ad) (good_full d (data_readback d ad)))
    (full_meet_event d.m ⟨flip_core_borel d n,flip_core_full d n⟩
      (full_meet_event d.m (full_not_zero d.m (exceptions_zero d ad n))
        (full_not_zero d.m (energy_exceptions_null d ad n))))

theorem posterior_core_mem (ad : AD M) (n : N M) (x : Real M) (u : M.mem x.v (posteriorCore d n)) :
    M.mem x.v (flipCore d n) ∧ M.mem (observes d x).v (kernelNames d) ∧
    (∀ k, prefixWeight d (Cyl x k) (observes d x) ≠ M.empty) ∧
    (∀ j, tendsToCut M (fun k => posteriorPath d n j k x) (indexIndicator d n j x)) ∧
    ∀ j, CutSummable M (fun k => costPath d n j k x) := by
  simp only [posteriorCore,tapeMeet_spec,clopenDiff_spec] at u
  obtain ⟨⟨g,h⟩,v,⟨_,a⟩,_,b⟩ := u
  have y := ((pull_mem _ _ _ _).mp g).2
  rw [view_eq] at y
  have z : ¬ energyExceptions d n x :=
    fun t => b ((tapeSet_real (P:=energyExceptions d n)
      (tape_ex (F:=excessive d n) (energy_exception_code d n)) _).mpr t)
  refine ⟨v,y,fun k => ?_,posterior_converges d ad n x
    (fun t => a ((tapeSet_real (exceptions_code d n) x).mpr t)),fun j => cost_summable d ad n j x g z⟩
  change M.mem (observes d x).v (kernelNames d) at y
  rw [prefix_on_names d ad y (k:=k) ⟨x,rfl⟩]
  apply (good_history d (data_readback d ad) h).2
  rw [inputCell_spec,view_eq]
  exact ⟨(M.power_spec _ _).mpr x.sub,own _ _⟩

end IU881.Freeze
