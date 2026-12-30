import RelaySelectedCoordinatesNative
import RelaySelectedFactorCoherenceNative
import RelaySelectedQuotientRosterNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 34000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

variable {M : ZFCModel.{0}}

/-- An arrow is selected by its graph on the two chosen quotients. -/
private def SelectedFactorRead (M : ZFCModel.{0}) (P Q L z k : M.obj) :=
  ∃ s t p q r X Y, z = M.ordered s t ∧ M.atPair P z p ∧
    M.atPair Q s q ∧ M.atPair Q t r ∧ M.atPair L s X ∧ M.atPair L t Y ∧
    LevyGraph M k X Y ∧ SeedFactorCode M p q r k

/-- Select the stages and their factor maps in the same model. Graph
uniqueness transfers elementarity to every arrow in the selected roster. -/
theorem actual_selected_factor_diagram {δ W ℓ K I O N D P A a F : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (ax : M.mem A (M.app W δ)) (tr : M.isTrans A) (a0 : M.mem a A)
    (c : SelectedCoordinates M ℓ K I O N D P (M.app W δ))
    (fm : M.Map F I (M.app W δ))
    (uf : ∀ s, M.mem s I → SeedUltra M (M.app D s) (M.app F s))
    (cc : ∀ s, M.mem s I → SeedOmegaIntersection M (M.app D s) (M.app F s))
    (pull : ∀ s t, M.mem s I → M.mem t I → M.atPair O s t →
      SeedPullMeasure M (M.app D s) (M.app D t) (M.app F s) (M.app F t)
        (M.app P (M.ordered s t))) :
    ∃ L J Q S, M.Map L I (M.app W δ) ∧ M.Map Q I (M.app W δ) ∧ M.Map S I (M.app W δ) ∧
      (∀ i, M.mem i I → M.isTrans (M.app L i) ∧
        ExactSeedQuotient M (M.app D i) (M.app F i) A (M.app S i) (M.app L i) (M.app Q i)) ∧
      ActualDirectedElementaryDiagram M I O L J ∧
      ∀ s t f, M.mem s I → M.mem t I → M.atPair O s t → StageArrow M J s t f →
        SeedFactorCode M (M.app P (M.ordered s t)) (M.app Q s) (M.app Q t) f := by
  have nonempty : ∃ x, M.mem x A := ⟨a,a0⟩
  obtain ⟨L,Q,S,lm,qm,sm,charts⟩ :=
    actual_selected_quotient_roster h v ax tr nonempty c.domains fm uf cc
  have existsFactor s t (si : M.mem s I) (ti : M.mem t I) (st : M.atPair O s t) :
      ∃ k, Elementary M (M.app L s) (M.app L t) k ∧
        SeedFactorCode M (M.app P (M.ordered s t)) (M.app Q s) (M.app Q t) k := by
    obtain ⟨_,_,_,pm,_⟩ := c.read _ _ si ti st
    obtain ⟨k,el,read⟩ := intrinsic_seed_factor_elementary (charts _ si).2 (charts _ ti).2
      (uf _ si) (uf _ ti) nonempty pm (pull _ _ si ti st)
    exact ⟨k,el,(seed_factor_code_iff (charts _ si).2 (charts _ ti).2 pm el.1).mpr read⟩
  obtain ⟨R,rr⟩ := M.relate O (M.app W δ) (push P (push Q (M.env L)))
    (fun r => SelectedFactorRead M (r 2) (r 3) (r 4) (r 0) (r 1))
    (by unfold SelectedFactorRead LevyGraph SeedFactorCode SeedPullFunc; sets16410)
  change M.Rel O (M.app W δ) R (SelectedFactorRead M P Q L) at rr
  obtain ⟨J,jm,jr⟩ := select rr (by
    intro z zo
    obtain ⟨s,t,si,ti,rfl⟩ := c.edges _ zo
    obtain ⟨k,ke,code⟩ := existsFactor _ _ si ti zo
    exact ⟨k,rank_map_mem h v (lm.2 _ si).1 (lm.2 _ ti).1 ke.1,
      s,t,_,_,_,_,_,rfl,(c.projections.2 _ zo).2,(qm.2 _ si).2,(qm.2 _ ti).2,
      (lm.2 _ si).2,(lm.2 _ ti).2,LevyGraph.of_map ke.1,code⟩)
  have certify s t k (si : M.mem s I) (ti : M.mem t I) (st : M.atPair O s t)
      (ar : StageArrow M J s t k) :
      Elementary M (M.app L s) (M.app L t) k ∧
      SeedFactorCode M (M.app P (M.ordered s t)) (M.app Q s) (M.app Q t) k := by
    obtain ⟨z,rfl,zk⟩ := ar
    obtain ⟨s',t',p,q,r,X,Y,eq,zp,sq,tq,sx,ty,lev,code⟩ := jr (M.ordered s t) st
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    rw [map_at jm zk,← map_at lm sx,← map_at lm ty] at lev
    rw [map_at jm zk,← map_at c.projections zp,← map_at qm sq,← map_at qm tq] at code
    obtain ⟨f,fe,read⟩ := existsFactor _ _ si ti st
    have equal := seed_factor_code_unique code read lev.map fe.1
    exact ⟨equal.symm ▸ fe,code⟩
  refine ⟨L,J,Q,S,lm,qm,sm,charts,?_,fun _ _ _ si ti st ar => (certify _ _ _ si ti st ar).2⟩
  refine ⟨fun _ si => (charts _ si).1,?_,?_,?_,?_⟩
  · intro s t _ _ st
    exact ⟨_,M.ordered s t,rfl,(jm.2 _ st).2⟩
  · intro s t k si ti st ar
    exact (certify _ _ _ si ti st ar).1
  · intro s t f g ff gg
    obtain ⟨z,rfl,hf⟩ := ff
    obtain ⟨z',rfl,hg⟩ := gg
    exact (map_at jm hf).symm.trans (map_at jm hg)
  · intro s t u f g k si ti ui st tu ff gg kk
    have su := c.order.transitive _ _ _ st tu
    obtain ⟨_,_,_,pm,_⟩ := c.read _ _ si ti st
    obtain ⟨_,_,_,pm',_⟩ := c.read _ _ ti ui tu
    obtain ⟨_,_,_,pm'',_⟩ := c.read _ _ si ui su
    have a₁ := certify _ _ _ si ti st ff
    have a₂ := certify _ _ _ ti ui tu gg
    have a₃ := certify _ _ _ si ui su kk
    exact actual_selected_seed_factor_cocycle (charts _ si).2 (charts _ ti).2 (charts _ ui).2
      pm pm' pm'' (c.cocycle si ti ui st tu)
      a₁.1.1 a₂.1.1 a₃.1.1 a₁.2 a₂.2 a₃.2

end IU13B2.Dyadic.InternalTree.Loom.RankSets
