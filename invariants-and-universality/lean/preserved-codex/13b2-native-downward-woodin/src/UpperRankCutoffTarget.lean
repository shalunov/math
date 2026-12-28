import UpperRankCutoffRepresentatives

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H C A Y j K G ell R Z U q P N : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
include h v

/-- A genuine model-coded transitive collapse of the actual cutoff
factor range yields a target in Vκ. The code stock and its composed
surjection are used directly; neither the image U nor its elements are
assumed to be rank-bounded in the original target. -/
theorem actual_cutoff_transitive_target_rank
    (cr : M.mem C (M.app H κ)) (ar : M.mem A (M.app H κ)) (lr : M.mem ell (M.app H κ))
    (gm : M.Map G M.omega C) (km : M.Map K C Z)
    (functions : ∀ d, M.mem d C → ∀ f, M.mem f (M.app K d) → M.Map f d A)
    (reps : ∀ r, M.mem r R → FactorRepresentative M C Y j K r ∧ CutoffRepresentative M G ell r)
    (qm : M.Map q R U)
    (image : ∀ u, M.mem u U ↔ ∃ r, M.mem r R ∧ M.atPair q r u)
    (pm : M.Map P U N) (onto : M.Onto P U N) (tr : M.isTrans N) :
    M.mem N (M.app H κ) := by
  obtain ⟨_,sm⟩ := actual_cutoff_factor_stock_small h v cr ar lr gm km functions reps
  obtain ⟨W,wp⟩ := M.cartesian R N
  obtain ⟨f,fm,_,frel⟩ := internal_compose_graph qm pm wp
  refine rank_mem_of_small_transitive_onto h v sm fm (fun t ht => ?_) tr
  obtain ⟨u,hu,p⟩ := onto _ ht
  obtain ⟨r,hr,qr⟩ := (image _).mp hu
  have pu : M.atPair P u t := p ▸ (pm.2 _ hu).2
  exact ⟨r,hr,map_at fm ((frel _ _).mpr ⟨u,qr,pu⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
