import RelaySelectedEvaluationNative
import RelaySelectedFactorDiagramNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 34000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- The internal selection formula reads a representative, its image
under the issuer, and the value of that image at the support itself. -/
private def SelectedEvaluationRead (M : ZFCModel.{0}) (L Q j Z s b : M.obj) :=
  ∃ l q, M.atPair L s l ∧ M.atPair Q s q ∧ AttemptAtomic M b l Z ∧
    ∀ f x g y, M.atPair q f x → M.atPair j f g → M.atPair g s y → M.atPair b x y

/-- The common target consists of exactly the values of the chosen
evaluation maps. The original support projections give commutation. -/
theorem actual_selected_evaluation_mount {δ W ℓ K I O N D P X Y j A F L Q S J : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (c : SelectedCoordinates M ℓ K I O N D P (M.app W δ))
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (kx : M.mem K X)
    (fix : ∀ i, M.mem i M.omega → M.app j i = i)
    (ax : M.mem A (M.app W δ))
    (sec : ∀ s, M.mem s I → M.mem s (M.app j (M.app D s)) ∧
      SeedSection M j (M.app D s) s (M.app F s))
    (lm : M.Map L I (M.app W δ)) (qm : M.Map Q I (M.app W δ))
    (sm : M.Map S I (M.app W δ))
    (rows : ∀ s, M.mem s I → M.isTrans (M.app L s) ∧
      ExactSeedQuotient M (M.app D s) (M.app F s) A (M.app S s) (M.app L s) (M.app Q s))
    (diag : ActualDirectedElementaryDiagram M I O L J)
    (fac : ∀ s t f, M.mem s I → M.mem t I → M.atPair O s t → StageArrow M J s t f →
      SeedFactorCode M (M.app P (M.ordered s t)) (M.app Q s) (M.app Q t) f) :
    ∃ T C B, M.sub T (M.app j A) ∧ ActualDirectedLimitMount M I O L J T C B ∧
      ∀ s, M.mem s I → ∀ f, M.mem f (M.app S s) →
        M.app (M.app B s) (M.app (M.app Q s) f) = M.app (M.app j f) s := by
  have tr := v.trans h.1.1 (at_top _ _)
  have dx s (si : M.mem s I) := inc _ (c.domains.2 _ si).1
  have sx s (si : M.mem s I) := inc _ (sm.2 _ si).1
  have fx s (si : M.mem s I) f (fs : M.mem f (M.app S s)) := tx _ (sx _ si) _ fs
  have moved s (si : M.mem s I) f (fs : M.mem f (M.app S s)) :=
    elementary_literal_map_image el tx ty (dx _ si) (inc _ ax) (fx _ si _ fs)
      (((rows _ si).2.stock _).mp fs)
  obtain ⟨C,prod⟩ := M.cartesian (M.app W δ) (M.app j A)
  obtain ⟨R,rr⟩ := M.relate I (M.power C) (push L (push Q (push j (M.env (M.app j A)))))
    (fun z => SelectedEvaluationRead M (z 2) (z 3) (z 4) (z 5) (z 0) (z 1))
    (by unfold SelectedEvaluationRead AttemptAtomic LevyGraph; sets16410)
  change M.Rel I (M.power C) R (SelectedEvaluationRead M L Q j (M.app j A)) at rr
  obtain ⟨B,bm,br⟩ := select rr (by
    intro s si
    have pd := inc _ (rank_power_mem h v (c.domains.2 _ si).1)
    have chart := (rows _ si).2
    obtain ⟨b,atom,read⟩ := actual_selected_evaluation el tx ty pd (inc _ ax)
      (sx _ si) (sec _ si).1 (sec _ si).2 chart
    have sub : M.sub b C := by
      intro z zb
      obtain ⟨x,xl,rfl⟩ := atom.1.map.1 _ zb
      exact (prod _).mpr ⟨x,_,tr _ (lm.2 _ si).1 _ xl,(atom.1.map.2 _ xl).1,rfl⟩
    refine ⟨b,(M.laws.power_spec _ _).mpr sub,_,_,(lm.2 _ si).2,(qm.2 _ si).2,atom,?_⟩
    intro f x g y qf fg gy
    have fs := (pair_domain chart.map qf).1
    rw [← map_at el.1 fg] at gy
    rw [← map_at chart.map qf,← map_at (moved _ si _ fs) gy,← read _ fs]
    exact (atom.1.map.2 _ (chart.map.2 _ fs).1).2)
  have eval s (si : M.mem s I) :
      AttemptAtomic M (M.app B s) (M.app L s) (M.app j A) ∧
      ∀ f, M.mem f (M.app S s) →
        M.app (M.app B s) (M.app (M.app Q s) f) = M.app (M.app j f) s := by
    obtain ⟨l,q,sl,sq,atom,read⟩ := br _ si
    rw [← map_at lm sl] at atom
    rw [← map_at qm sq] at read
    refine ⟨atom,?_⟩
    intro f fs
    exact map_at atom.1.map (read _ _ _ _ ((rows _ si).2.map.2 _ fs).2
      (el.1.2 _ (fx _ si _ fs)).2 ((moved _ si _ fs).2 _ (sec _ si).1).2)
  have commute s t k x (si : M.mem s I) (ti : M.mem t I) (st : M.atPair O s t)
      (ar : StageArrow M J s t k) (xl : M.mem x (M.app L s)) :
      M.app (M.app B t) (M.app k x) = M.app (M.app B s) x := by
    have lo := (rows _ si).2
    have hi := (rows _ ti).2
    obtain ⟨f,fs,rfl⟩ := lo.onto _ xl
    obtain ⟨_,_,_,pm,_⟩ := c.read _ _ si ti st
    obtain ⟨g,gm,pull⟩ := actual_seed_pull_function pm ((lo.stock _).mp fs)
    have gs := (hi.stock _).mpr gm
    have km := (diag.admissible _ _ _ si ti st ar).1
    have rep := (seed_factor_code_iff lo hi pm km).mp (fac _ _ _ si ti st ar) _ _ fs gs pull
    have px := inc _ (c.projections.2 _ st).1
    have pm' := elementary_literal_map_image el tx ty (dx _ ti) (dx _ si) px pm
    have pull' := elementary_bounded_seed_pull_image el tx ty px (fx _ si _ fs) (fx _ ti _ gs) pull
    have atSeed := pm'.2 _ (sec _ ti).1
    have eq := actual_selected_projection_at_seed h v c inc el tx ty kx fix si ti st
      (sec _ si).1 (sec _ ti).1 atSeed.1 atSeed.2
    rw [rep,(eval _ ti).2 _ gs,(eval _ si).2 _ fs,
      seed_pull_function_read pm' (moved _ si _ fs) (moved _ ti _ gs) pull' (sec _ ti).1,eq]
  obtain ⟨T,cut⟩ := M.cut (M.app j A) (M.env B)
    (fun z => ∃ s b x, M.atPair (z 1) s b ∧ M.atPair b x (z 0)) (by sets16410)
  change ∀ y, M.mem y T ↔ M.mem y (M.app j A) ∧
    ∃ s b x, M.atPair B s b ∧ M.atPair b x y at cut
  refine ⟨T,M.power C,B,fun _ yt => ((cut _).mp yt).1,
    ⟨bm,?_,commute,?_⟩,fun _ si => (eval _ si).2⟩
  · intro s si
    have atom := (eval _ si).1
    have into : M.Map (M.app B s) (M.app L s) T := by
      refine ⟨atom.1.map.1,?_⟩
      intro x xl
      have hit := atom.1.map.2 _ xl
      exact ⟨(cut _).mpr ⟨hit.1,s,_,x,(bm.2 _ si).2,hit.2⟩,hit.2⟩
    exact ⟨LevyGraph.of_map into,atom.2⟩
  · intro y yt
    obtain ⟨_,s,b,x,sb,xy⟩ := (cut _).mp yt
    have si := (pair_domain bm sb).1
    rw [← map_at bm sb] at xy
    have m := (eval _ si).1.1.map
    exact ⟨s,x,si,(pair_domain m xy).1,map_at m xy⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
