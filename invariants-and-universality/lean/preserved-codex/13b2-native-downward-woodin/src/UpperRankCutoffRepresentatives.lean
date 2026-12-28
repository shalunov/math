import UpperRankFunctionFamily
import RelayMultiSeedRosterNative

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H C A Y j K G ell R Z : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)

private theorem graph_mem_product_power {d a x y f P : M.obj}
    (p : M.Product x y P) (dx : M.sub d x) (ay : M.sub a y) (fm : M.Map f d a) :
    M.mem f (M.power P) :=
  (M.laws.power_spec _ _).mpr (by
    intro z hz
    obtain ⟨i,hi,ij⟩ := fm.1 _ hz
    exact (p _).mpr ⟨i,_,dx _ hi,ay _ (fm.2 _ hi).1,ij⟩)

include h v

/-- Every actual cutoff factor representative belongs to one fixed
rank-bounded code carrier. This applies to the literal restriction
produced by cutoff_factor_range, not to the unrestricted target's
ordinal coordinates. It bounds the cardinal of the full representation
stock before taking its factor image or a transitive collapse. -/
theorem actual_cutoff_factor_stock_small
    (cr : M.mem C (M.app H κ)) (ar : M.mem A (M.app H κ)) (lr : M.mem ell (M.app H κ))
    (gm : M.Map G M.omega C) (km : M.Map K C Z)
    (functions : ∀ d, M.mem d C → ∀ f, M.mem f (M.app K d) → M.Map f d A)
    (reps : ∀ r, M.mem r R → FactorRepresentative M C Y j K r ∧ CutoffRepresentative M G ell r) :
    M.mem R (M.app H κ) ∧ Small M κ R := by
  let U := M.sUnion C
  have ur : M.mem U (M.app H κ) := rank_union_mem h v cr
  obtain ⟨S,sp⟩ := M.cartesian M.omega ell
  have sr := limit_rank_product_object h v (rank_omega_mem h v) lr sp
  obtain ⟨P,pp⟩ := M.cartesian U A
  have pr := limit_rank_product_object h v ur ar pp
  obtain ⟨F,fp⟩ := M.cartesian C (M.power S)
  have fr := limit_rank_product_object h v cr (rank_power_mem h v sr) fp
  obtain ⟨N,np⟩ := M.cartesian F (M.power P)
  have nr := limit_rank_product_object h v fr (rank_power_mem h v pr) np
  have bounded : M.sub R N := by
    intro r rr
    obtain ⟨r0,r1⟩ := reps r rr
    obtain ⟨d,z,f,W,dc,_,_,kp,fw,e⟩ := r0
    obtain ⟨n,b,x,g,k,gb,xmap,kb,er⟩ := r1
    have p := e.symm.trans er
    rw [kb] at p
    obtain ⟨eq1,eq2⟩ := ordered_inj (M := M) p
    obtain ⟨ed,ez⟩ := ordered_inj (M := M) eq1
    subst b x g
    have nn := (pair_domain gm gb).1
    have az : M.mem z (M.power S) :=
      graph_mem_product_power sp (M.omega_ord.1 _ nn) (fun _ q => q) (supportMap_iff.mp xmap)
    have du : M.sub d U := fun t td => (M.laws.union_spec _ _).mpr ⟨d,dc,td⟩
    have fm := functions _ dc f (map_at km kp ▸ fw)
    have bf : M.mem f (M.power P) := graph_mem_product_power pp du (fun _ q => q) fm
    exact (np _).mpr ⟨_,f,(fp _).mpr ⟨d,z,dc,az,rfl⟩,bf,e⟩
  have rr := rank_subset_mem v nr bounded
  exact ⟨rr,rank_member_small h v rr⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
