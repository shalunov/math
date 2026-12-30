import RelayDirectedSeedCopyNative
import RelayCopyStockRostersNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- For stages presented by scalar quotients, the target mount and a
pair of factor codes on one outgoing edge per index determine an actual
copy branch. The original tree can branch and need not be directed.
The root map is calculated on all representatives. -/
theorem actual_same_model_branch_from_seed_diagram
    {κ η H H' p A I O L E J F U Z O' L' J' T' C' B' U' Z' Q Q' V V' : M.obj}
    {D S : M.obj → M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (forward : ∀ i j, M.atPair O i j → M.mem i j)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (lm : M.Map L M.omega U)
    (em : ∀ i, M.mem i M.omega → ∃ q, M.atPair E i q ∧ M.Map q M.omega (M.app L i))
    (ef : ∀ i a b, M.atPair E i a → M.atPair E i b → a = b)
    (edom : ∀ i a, M.atPair E i a → M.mem i M.omega)
    (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) Z)
    (start : M.mem M.empty I) (sub : M.sub I M.omega)
    (h : Inaccessible M κ) (v : levels M κ H)
    (h' : Inaccessible M η) (v' : levels M η H')
    (pre : Elementary M (M.app H κ) (M.app H' η) p)
    (fix : ∀ n, M.mem n M.omega → M.app p n = n)
    (ax : M.mem A (M.app H κ)) (a0 : ∃ x, M.mem x A)
    (dr : CodedDirected M I O') (d' : ActualDirectedElementaryDiagram M I O' L' J')
    (mount' : ActualDirectedLimitMount M I O' L' J' T' C' B')
    (lm' : M.Map L' I U') (bd' : ∀ i, M.mem i I → M.sub (M.app L' i) Z')
    (qm : M.Map Q I V) (qm' : M.Map Q' I V')
    (seeds : ∀ i, M.mem i I → CopySeed M (M.app H κ) p A (D i) (S i)
      (M.app L i) (M.app L' i) (M.app Q i) (M.app Q' i))
    (step : ∀ i, M.mem i I → ∃ j f g P, M.mem j I ∧ M.atPair O i j ∧ M.atPair O' i j ∧
      StageArrow M J i j f ∧ StageArrow M J' i j g ∧
      M.mem P (M.app H κ) ∧ M.Map P (D j) (D i) ∧
      SeedFactorCode M P (M.app Q i) (M.app Q j) f ∧
      SeedFactorCode M (M.app p P) (M.app Q' i) (M.app Q' j) g) :
    ∃ π, Elementary M (M.app L M.empty) T' π ∧
      (∀ a, M.mem a (S M.empty) →
        M.app π (M.app (M.app Q M.empty) a) =
          M.app (M.app B' M.empty) (M.app (M.app Q' M.empty) (M.app p a))) ∧
      SameModelCopiedBranch M L O J E π T' U ∧
      ∀ π₀, M.Map π₀ (M.app L M.empty) T' →
        (∀ a, M.mem a (S M.empty) →
          M.app π₀ (M.app (M.app Q M.empty) a) =
            M.app (M.app B' M.empty) (M.app (M.app Q' M.empty) (M.app p a))) → π₀ = π := by
  have bound i (ii : M.mem i I) := bd _ (sub _ ii)
  obtain ⟨W,N,nm,el,ev,square⟩ :=
    actual_seed_chart_roster h v h' v' pre fix ax a0 bound bd' qm qm' seeds
  obtain ⟨Y,C,cm,read⟩ := actual_copied_elementary_roster (X := M.app L) (Y := M.app L')
    nm mount'.maps bound el (fun _ ii => actual_directed_limit_mount_elementary dr d' mount' lm' bd' ii)
  obtain ⟨_,_,_,_,_,_,_,_,_,lo,_⟩ := (seeds _ start).evidence
  have eval a (ai : M.mem a (S M.empty)) :
      M.app (M.app C M.empty) (M.app (M.app Q M.empty) a) =
        M.app (M.app B' M.empty) (M.app (M.app Q' M.empty) (M.app p a)) := by
    rw [(read _ start).2 _ (lo.map.2 _ ai).1,ev _ start _ ai]
  refine ⟨_,(read _ start).1,eval,actual_same_model_copied_branch_from_roster
    orig forward trans lm em ef edom bd start sub cm (fun _ ii => (read _ ii).1) ?_,?_⟩
  · intro i ii
    obtain ⟨j,f,g,P,ji,ij,ij',ff,gg,px,pm,old,new⟩ := step _ ii
    have fm := (orig.admissible _ _ _ (sub _ ii) (sub _ ji) (.inr ij) ff).1
    have gm := (d'.admissible _ _ _ ii ji ij' gg).1
    refine ⟨j,f,ji,ij,ff,?_⟩
    intro x xx
    rw [(read _ ji).2 _ (fm.2 _ xx).1,square _ _ _ _ _ ii ji px pm fm gm old new _ xx,
      mount'.commute _ _ _ _ ii ji ij' gg ((el _ ii).1.2 _ xx).1,(read _ ii).2 _ xx]
  · intro π₀ pm reads
    have eq x (xx : M.mem x (M.app L M.empty)) : M.app π₀ x = M.app (M.app C M.empty) x := by
      obtain ⟨a,ai,rfl⟩ := lo.onto _ xx
      exact (reads _ ai).trans (eval _ ai).symm
    have root := (read _ start).1.1
    apply M.laws.ext
    intro z
    constructor
    · intro z0
      obtain ⟨x,xx,rfl⟩ := pm.1 _ z0
      rw [eq _ xx]
      exact (root.2 _ xx).2
    · intro zr
      obtain ⟨x,xx,rfl⟩ := root.1 _ zr
      rw [← eq _ xx]
      exact (pm.2 _ xx).2

end IU13B2.Dyadic.InternalTree.Loom.RankSets
