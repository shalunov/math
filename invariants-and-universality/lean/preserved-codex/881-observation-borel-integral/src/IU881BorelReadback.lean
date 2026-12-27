import IU881FiniteBins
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
variable (d : PriceData M)

/-- The same-model bounded convergence step. A half-mesh on the good
part and a half-mesh of bad mass suffice for each desired precision. -/
theorem delayed_convergence (u : delayedReadback M d.G d.B d.μ E Dset d.a)
    (e : M.mem E (ActualBorel M)) (s : M.mem Dset (ActualBorel M)) (h : read M d.μ Dset = CutOne M) :
    lowerIntegral d E = read M d.μ (marked M d.a E) := by
  have a := integral_cut d e
  have b := d.m.1.1.2 _ (marked_borel d.a e)
  have y (m : N M) : closeCuts M (lowerIntegral d E) (read M d.μ (marked M d.a E)) (mesh m) := by
    obtain ⟨i,l⟩ := late_bad_small d u e s h (S m) (S m)
    have k := stop_total_error d u e s (S m) i
    have c := mesh_mem (S m)
    have z := d.m.1.1.2 _ (borel_diff_two e (borel_meet (borel_meet e s) (safe_borel d u (S m) i)))
    have t := cut_add_mono c z c c (subId _) (l i (refl _))
    rw [mesh_half] at t
    exact ⟨subChain k.1 (cut_add_mono b (cutAdd_mem c z) b (mesh_mem m) (subId _) t),
      subChain k.2 (cut_add_mono a (cutAdd_mem c z) a (mesh_mem m) (subId _) t)⟩
  exact eqSub (mesh_close a b (fun m => (y m).1)) (mesh_close b a (fun m => (y m).2))

theorem integral_cylinders (v : observationReadback M d.G d.B d.μ) (n : N M) (r : Real M) :
    read M (observationIntegral d) (TapeCylinder M n r) =
    read M (aMeasure M d.G d.B d.μ d.a) (TapeCylinder M n r) := by
  obtain ⟨S,b,h,t⟩ := v
  have y := native_borel_cylinder n r
  rw [obsIntegral_read d y,aMeasure_read _ _ _ _ y,pull_cylinder]
  exact delayed_convergence d ((t d.a).2.2.2.2.2 (Cyl r n)).1
    (observationCell_borel d.e _) b h

theorem integral_total (v : observationReadback M d.G d.B d.μ) :
    read M (observationIntegral d) (IU882.C M) =
      read M (aMeasure M d.G d.B d.μ d.a) (IU882.C M) ∧
    read M (observationIntegral d) (IU882.C M) = read M d.μ (inputCell M d.a) := by
  have t := integral_cylinders d v 0 (zeroTape M)
  rw [tapeCylinder_zero] at t
  refine ⟨t,?_⟩
  rw [t,aMeasure_read _ _ _ _ (actualBorel_sigma M).2.1,pull_top,marked,
    meet_top (show M.mem (inputCell M d.a) (ActualBorel M) from native_borel_cylinder _ _)]

theorem integral_eq_marked (v : observationReadback M d.G d.B d.μ) :
    observationIntegral d = aMeasure M d.G d.B d.μ d.a := by
  have t := integral_total d v
  apply finite_eq_of_cylinders (obsIntegral_law d) (aMeasure_law d.m d.e d.a)
  intro n r
  rcases casesN n with z|_
  · rw [z,tapeCylinder_zero]
    exact t.1
  exact integral_cylinders d v n r

/-- A single graph equality on the model's whole coded Borel domain.
Both sides are finite cut laws. Neither is normalized. -/
def borelReadback :=
  FiniteCutLaw M (aMeasure M d.G d.B d.μ d.a) ∧
  FiniteCutLaw M (observationIntegral d) ∧
  read M (observationIntegral d) (IU882.C M) = read M d.μ (inputCell M d.a) ∧
  observationIntegral d = aMeasure M d.G d.B d.μ d.a ∧
  ∀ E, M.mem E (ActualBorel M) →
    M.mem (obsPull M d.G d.B E) (ActualBorel M) ∧
    lowerIntegral d (obsPull M d.G d.B E) =
      read M d.μ (marked M d.a (obsPull M d.G d.B E))

theorem readback_all_borel (v : observationReadback M d.G d.B d.μ) : borelReadback d := by
  have h := integral_eq_marked d v
  refine ⟨aMeasure_law d.m d.e d.a,obsIntegral_law d,(integral_total d v).2,h,fun E b =>
    ⟨pull_borel d.e b,?_⟩⟩
  rw [← obsIntegral_read d b,h,aMeasure_read _ _ _ _ b]

theorem observation_borel_integral_readback (ad : AD M) (e : obstructs p G B) :
    ∃! μ, ∃ m : NativeFair M μ, ∀ a : N M, borelReadback (M:=M) ⟨G,B,μ,a,p,m,e⟩ := by
  obtain ⟨μ,⟨m,_,_,v⟩,_⟩ := observation_martingale_readback ad e
  exact ⟨μ,⟨m,fun a => readback_all_borel (M:=M) ⟨G,B,μ,a,p,m,e⟩ v⟩,
    fun _ h => native_fair_unique h.choose m⟩

end IU881.Freeze
