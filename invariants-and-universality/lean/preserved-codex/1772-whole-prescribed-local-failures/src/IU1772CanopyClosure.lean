import IU1772CanopySum
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


variable (d : OpenBand N r O t k c)
include d

theorem small_point (xm : x ∈ N) : SmallIn N c {x} := by
  have W := d.space
  have em := empty_mem W d.rm
  refine ⟨_,d.tc,d.inf.1.1,_,singleton_mem W (W.pairing xm em),⟨?_,?_⟩,?_⟩
  · intro v h
    rw [mem_singleton.mp h]
    exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,t0 d.toCut⟩
  · intro v h
    rw [mem_singleton.mp h]
    exact ⟨_,mem_singleton.mpr rfl,fun _ g => (pair_inj.mp (mem_singleton.mp g)).2⟩
  exact fun _ _ _ p q => (pair_inj.mp ((mem_singleton.mp p).trans (mem_singleton.mp q).symm)).1

theorem small_patch (em : E ∈ N) (h : x ∈ r)
    (l : ∀ y ∈ patch N O r E x, SmallIn N c (payload r E y)) :
    SmallIn N c (patch N O r E x) := by
  have W := d.space
  have xm := W.down d.rm h
  have m := front_mem W d.om d.rm em xm
  have pm (n : Nat) := payload_mem' W d.rm m (W.down d.om (d.digits.mem n))
  rw [patch_union]
  refine sum_rows d d.om ⟨_,oc d,d.digits.1,identity_below W d.om (fun _ h => h)⟩ d.rm m ?_
  intro i k
  obtain ⟨n,rfl⟩ := (d.digits.2 i).mp k
  clear k
  induction n with
  | zero =>
    exact small_sub W (cmem d) (small_point d xm) (pm 0) fun _ g =>
      mem_singleton.mpr (zero_end (rel_pair.mp (payload_iff.mp g).2).2.2).symm
  | succ n ih =>
    have s := sum_rows d (pm n) ih d.rm em fun _ e => l _ (patch_iff.mpr
      ⟨(payload_iff.mp e).1,_,d.digits.mem n,(rel_pair.mp (payload_iff.mp e).2).2.2⟩)
    have u := collect_mem W d.rm (pm n) em
    refine small_sub W (cmem d) (small_union W (cmem d) d.rc (pm n) u ih s) (pm (n+1)) ?_
    intro y k
    obtain ⟨yr,b⟩ := payload_iff.mp k
    obtain ⟨z,zr,p,q⟩ := peel W d.rm (rel_pair.mp b).2.2
    have zn : z ∈ payload r (Patches.front N O r E x) (num n) := payload_iff.mpr ⟨zr,rel_pair.mpr ⟨d.digits.mem n,zr,p⟩⟩
    rcases q with rfl|e
    · exact mem_union.mpr (.inl zn)
    exact mem_union.mpr (.inr (collect_iff.mpr ⟨yr,z,zn,e⟩))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
end
