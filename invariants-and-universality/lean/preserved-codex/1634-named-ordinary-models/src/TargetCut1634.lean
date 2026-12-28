import ResolvedLimit1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A O H K : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

theorem Lands.unique (a : Lands M A x) (b : Lands M A y) : x = y := by
  rcases a with ⟨_,_,_,_,rfl,rfl⟩|rfl <;> rcases b with ⟨_,_,_,_,rfl,k⟩|k
  · exact (image_inj k).2
  · exact (image_ne_ban k).elim
  · exact (image_ne_ban k.symm).elim
  exact (pair_inj.mp k).2

include B in
theorem Admits.lands (bm : b ∈ M) (db : d ⊆ b) (h : Admits C F J i A q d) :
    ∃ z ∈ d, Lands M A z := by
  rcases h with ⟨_,m,rfl⟩|⟨x,l,z,m,rfl,_⟩
  · exact ⟨_,m,.inr rfl⟩
  exact ⟨_,m,.inl ⟨_,B.transitive bm l,is_img B bm l (db m)⟩⟩

include B v s in
theorem GView.targets (h : GView C q d e r) : Targets M r d :=
  fun _ _ _ _ m => (h.admits B s m).lands B v.second.1 h.graph.1

def Crop (M K r : ZFSet.{u}) :=
  ZFSet.sep (fun u => ∃ i ∈ M, ∃ A ∈ M, u = pair i A ∧ ∃ z ∈ K, Lands M A z) r

def Slice (K d : ZFSet.{u}) := ZFSet.sep (fun i => i ∈ K) d
def EdgeSlice (K d e : ZFSet.{u}) := ZFSet.sep (fun t => t ∈ prod (Slice K d) (Slice K d)) e

theorem crop_sub (M K r : ZFSet.{u}) : Crop M K r ⊆ r := fun _ h => (mem_sep.mp h).1

include B in
theorem crop_in (km : K ∈ M) (rm : r ∈ M) : Crop M K r ∈ M := by
  have u := B.space
  have w := ((two km (B.transitive B.bits one_digit)).cons (B.transitive B.bits zero_digit))
  exact coded u rm w (by unfold Lands; space_def u w; all_goals exact input.up.up)

include B in
theorem domain_slice_in (km : K ∈ M) (dm : d ∈ M) : Slice K d ∈ M := B.sep dm (by internal_def)

include B in
theorem edge_domain_slice_in (km : K ∈ M) (dm : d ∈ M) (em : e ∈ M) : EdgeSlice K d e ∈ M := by
  have m := B.space.prod (domain_slice_in B km dm) (domain_slice_in B km dm)
  exact B.sep em (by internal_def)

include B in
theorem crop_at (rm : r ∈ M) :
    pair i A ∈ Crop M K r ↔ pair i A ∈ r ∧ ∃ z ∈ K, Lands M A z := by
  constructor
  · intro m
    obtain ⟨a,_,_,_,_,e,t⟩ := mem_sep.mp m
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨a,t⟩
  rintro ⟨m,t⟩
  obtain ⟨im,am⟩ := B.unpair (B.transitive rm m)
  exact mem_sep.mpr ⟨m,_,im,_,am,rfl,t⟩

end IU1634.Internal
