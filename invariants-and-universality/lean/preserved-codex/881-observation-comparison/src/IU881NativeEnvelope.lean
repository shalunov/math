import IU881FlipBayes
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

def clopenRestriction (M : Model.{u}) (μ : M.obj) :=
  graphOn M (ClopenSpace M) (read M μ)

theorem local_borel (c : InternallyClopen M X) : M.mem X (ActualBorel M) :=
  actualBorel_open ⟨c.1,tapeLocal_open c.2.choose_spec⟩

theorem clopenRestriction_read (μ : M.obj) (c : InternallyClopen M X) :
    read M (clopenRestriction M μ) X = read M μ X :=
  rd_graph ((V.const μ).rd (V.root M)) ((clopenSpace_spec _).mpr c)

theorem native_content (m : BorelProbability M μ) :
    ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) (clopenRestriction M μ) := by
  refine ⟨maps_graph ((V.const μ).rd (V.root M))
    (fun X v => m.1.2 X (local_borel ((clopenSpace_spec X).mp v))),
    (clopenRestriction_read μ (clopen_empty M)).trans m.2.1,
    (clopenRestriction_read μ (clopen_full M)).trans m.2.2.1,?_⟩
  intro E F G h f g
  have s : E = TapeUnion M F G := M.ext _ _ (fun x => (h.1 x).trans (tapeUnion_spec _ _ _).symm)
  rw [s,clopenRestriction_read μ (tapeUnion_clopen f g),clopenRestriction_read μ f,
    clopenRestriction_read μ g,cutOperator_read false (m.1.2 _ (local_borel f)) (m.1.2 _ (local_borel g))]
  exact probability_add_two m (local_borel f) (local_borel g) h.2

theorem native_outer_read (ad : AD M) (m : BorelProbability M μ) (x : M.mem X (ActualBorel M)) :
    read M μ X = OuterCandidate M (clopenRestriction M μ) X := by
  have w := native_content m
  have eq : μ = ActualMeasure M (clopenRestriction M μ) :=
    probability_eq_of_cylinders m (actual_borel_probability ad w) (fun n z =>
      ((actual_borel_probability_clopen w (tapeCylinder_clopen n z)).trans
        (clopenRestriction_read μ (tapeCylinder_clopen n z))).symm)
  exact (congrArg (fun ν => read M ν X) eq).trans (actualMeasure_read _ x)

/-- A uniform lower cut bound on open supersets passes to the set itself. -/
theorem native_open_inf (ad : AD M) (m : BorelProbability M μ) (x : M.mem X (ActualBorel M))
    (t : M.mem T (NumberCuts M)) (g : ∀ U, OpenAbove M X U → M.sub T (read M μ U)) :
    M.sub T (read M μ X) := by
  rw [native_outer_read ad m x]
  apply outer_directed_greatest t
  intro U u
  rw [← outer_agrees_open (native_content m) u.1,← native_outer_read ad m (actualBorel_open u.1)]
  exact g U u

theorem envelope_zero (ad : AD M) (m : BorelProbability M μ) (x : M.mem X (ActualBorel M))
    (r : M.mem R (NumberCuts M)) (small : ¬ M.sub (CutOne M) R)
    (g : ∀ U, OpenAbove M X U → M.sub (read M μ X) (CutMul M R (read M μ U))) :
    read M μ X = M.empty := by
  have b := (cut_comparable r (cutOne_mem M)).resolve_right small
  have a := m.1.2 _ x
  have p := probability_cut_bounded m x
  apply Classical.byContradiction
  intro no
  have gap : ¬ M.sub (read M μ X) (CutMul M R (read M μ X)) := by
    intro v
    apply small
    apply mass_cancel a no p (cutOne_mem M) r b
    rwa [cut_mul_one a,cutMul_comm a r]
  obtain ⟨q,f⟩ := reserve_gap a (cutMul_mem r a) gap
  have c := rationalCut_mem q
  apply cut_not_absorb_positive a p q
  apply native_open_inf ad m x (cutAdd_mem a c)
  intro U u
  have t := actualBorel_open u.1
  have s : R ≠ M.empty := by
    intro z
    have v := g U u
    rw [cutMul_comm r (m.1.2 _ t),z,cut_mul_zero (m.1.2 _ t)] at v
    exact no (eqSub v (subNil _))
  apply mass_cancel r s b (cutAdd_mem a c) (m.1.2 _ t) (probability_cut_bounded m t)
  have l := weakMul c r b
  rw [cutMul_comm c r] at l
  rw [cut_left_distrib r a c]
  exact subChain (cut_add_mono (cutMul_mem r a) (cutMul_mem r c) (cutMul_mem r a) c
    (subId _) l) (subChain f (g U u))

end IU881.Freeze
