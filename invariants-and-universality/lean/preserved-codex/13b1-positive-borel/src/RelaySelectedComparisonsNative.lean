import RelaySelectedSeedsImageNative
import RelaySelectedAnchorsNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- All quotient and arrow graphs on one support set. -/
structure SelectedDiagram (M : ZFCModel.{0}) (X I O D P F A L J Q S : M.obj) : Prop where
  models : M.Map L I X
  quotients : M.Map Q I X
  stocks : M.Map S I X
  rows : ∀ i, M.mem i I → M.isTrans (M.app L i) ∧
    ExactSeedQuotient M (M.app D i) (M.app F i) A (M.app S i) (M.app L i) (M.app Q i)
  diagram : ActualDirectedElementaryDiagram M I O L J
  factors : ∀ s t f, M.mem s I → M.mem t I → M.atPair O s t → StageArrow M J s t f →
    SeedFactorCode M (M.app P (M.ordered s t)) (M.app Q s) (M.app Q t) f

/-- The comparison includes an internal map roster, representative equations,
all factor squares, and the two elementary diagonals at each support. -/
structure SelectedComparison (M : ZFCModel.{0})
    (X p A I O D S L J Q L' J' Q' V C : M.obj) : Prop where
  seeds : ∀ i, M.mem i I → CopySeed M X p A (M.app D i) (M.app S i)
    (M.app L i) (M.app L' i) (M.app Q i) (M.app Q' i)
  maps : M.Map C I V
  elementary : ∀ i, M.mem i I → Elementary M (M.app L i) (M.app L' i) (M.app C i)
  read : ∀ i, M.mem i I → ∀ f, M.mem f (M.app S i) →
    M.app (M.app C i) (M.app (M.app Q i) f) = M.app (M.app Q' i) (M.app p f)
  commute : ∀ i j f g x, M.mem i I → M.mem j I → M.atPair O i j →
    StageArrow M J i j f → StageArrow M J' i j g → M.mem x (M.app L i) →
    M.app (M.app C j) (M.app f x) = M.app g (M.app (M.app C i) x)
  anchors : ∀ i, M.mem i I → ∃ e e',
    Elementary M A (M.app L i) e ∧ Elementary M (M.app p A) (M.app L' i) e' ∧
    (∀ f x, M.mem x A → SeedConstant M (M.app D i) A f x →
      M.app e x = M.app (M.app Q i) f) ∧
    (∀ f x, M.mem x (M.app p A) → SeedConstant M (M.app p (M.app D i)) (M.app p A) f x →
      M.app e' x = M.app (M.app Q' i) f) ∧
    ∀ x, M.mem x A → M.app (M.app C i) (M.app e x) = M.app e' (M.app p x)

/-- Construct the second quotient diagram and all the scalar comparisons
from the actual first diagram. No arrow or factor in the second diagram
is specified in advance. -/
theorem actual_selected_comparisons {δ W η R p X Y a K ℓ I O N D P F A b L J Q S : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R)
    (pre : Elementary M (M.app W δ) (M.app R η) p)
    (issuer : Elementary M X Y a) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (inc' : M.sub (M.app R η) Y)
    (kx : M.mem K (M.app W δ))
    (seeds : SelectedShortSeeds M ℓ K I O N D P F (M.app W δ))
    (ax : M.mem A (M.app W δ)) (tr : M.isTrans A) (a0 : M.mem b A)
    (old : SelectedDiagram M (M.app W δ) I O D P F A L J Q S)
    (agree : ∀ s, M.mem s I → ∀ B, M.sub B (M.app D s) → M.app p B = M.app a B) :
    ∃ D' P' F' L' J' Q' S' V C,
      SelectedShortSeeds M ℓ (M.app p K) I O N D' P' F' (M.app R η) ∧
      SelectedDiagram M (M.app R η) I O D' P' F' (M.app p A) L' J' Q' S' ∧
      (∀ s, M.mem s I → M.app D' s = M.app p (M.app D s)) ∧
      (∀ z, M.mem z O → M.app P' z = M.app p (M.app P z)) ∧
      (∀ s, M.mem s I → M.app F' s = M.app a (M.app F s)) ∧
      (∀ s, M.mem s I → M.app S' s = M.app p (M.app S s)) ∧
      SelectedComparison M (M.app W δ) p A I O D S L J Q L' J' Q' V C := by
  have tw := v.trans h.1.1 (at_top _ _)
  have tt := v'.trans h'.1.1 (at_top _ _)
  have fix := (actual_selected_omega_fixed pre tw tt (rank_omega_mem h v)).2
  have c := seeds.coordinates
  obtain ⟨D',P',F',sc,de,pe,fe⟩ := actual_selected_seeds_image h v h' v' pre issuer tx ty
    inc inc' kx seeds (fun _ si => agree _ si _ (fun _ z => z))
  obtain ⟨L',J',Q',S',lm',qm',sm',rows',diag',fac'⟩ :=
    actual_selected_factor_diagram h' v' (pre.1.2 _ ax).1 (pre.map_trans tt ax tr)
      ((pre.mem_iff (tw _ ax _ a0) ax).mpr a0) sc.coordinates sc.filters sc.ultra sc.complete sc.pull
  have se i (ii : M.mem i I) : M.app S' i = M.app p (M.app S i) := by
    have moved := actual_selected_stock_image h v h' v' pre (c.domains.2 _ ii).1 ax
      (old.stocks.2 _ ii).1 (old.rows _ ii).2.stock
    have st := (rows' _ ii).2.stock
    rw [de _ ii] at st
    exact M.laws.ext _ _ (fun f => (st f).trans (moved f).symm)
  have both i (ii : M.mem i I) : CopySeed M (M.app W δ) p A (M.app D i) (M.app S i)
      (M.app L i) (M.app L' i) (M.app Q i) (M.app Q' i) := by
    have dx := (c.domains.2 _ ii).1
    refine ⟨dx,(old.stocks.2 _ ii).1,X,Y,a,_,issuer,tx,inc _ (rank_power_mem h v dx),
      inc _ (seeds.filters.2 _ ii).1,agree _ ii,(old.rows _ ii).2,?_,seeds.ultra _ ii,?_⟩
    · rw [← de _ ii,← se _ ii,← fe _ ii]
      exact (rows' _ ii).2
    · rw [← de _ ii,← fe _ ii]
      exact sc.ultra _ ii
  have bd i (ii : M.mem i I) : M.sub (M.app L i) (M.app W δ) :=
    tw _ (old.models.2 _ ii).1
  have bd' i (ii : M.mem i I) : M.sub (M.app L' i) (M.app R η) := tt _ (lm'.2 _ ii).1
  obtain ⟨V,C,cm,elem,read,square⟩ := actual_seed_chart_roster
    (D := M.app D) (S := M.app S) h v h' v' pre fix ax ⟨_,a0⟩ bd bd' old.quotients qm' both
  refine ⟨D',P',F',L',J',Q',S',V,C,sc,⟨lm',qm',sm',rows',diag',fac'⟩,de,pe,fe,se,
    ⟨both,cm,elem,read,?_,fun _ ii => (both _ ii).anchors h v h' v' pre ax ⟨_,a0⟩ (read _ ii)⟩⟩
  intro s t f g x si ti edge sf tg xx
  obtain ⟨_,_,_,pm,_⟩ := c.read _ _ si ti edge
  have new := fac' _ _ _ si ti edge tg
  rw [pe _ edge] at new
  exact square _ _ _ _ _ si ti (c.projections.2 _ edge).1 pm
    (old.diagram.admissible _ _ _ si ti edge sf).1 (diag'.admissible _ _ _ si ti edge tg).1
    (old.factors _ _ _ si ti edge sf) new _ xx

end IU13B2.Dyadic.InternalTree.Loom.RankSets
