import IU1772PatchesMeet
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Patches
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


variable (d : PaletteBound.Cut N r O t k)
include d

theorem tm : t ∈ N := d.space.down d.rm d.tr
theorem km : k ∈ N := d.space.down d.rm d.kr
theorem tsq : Below N (prod t t) t := d.sq t d.tr d.inf
theorem ksq : Below N (prod k k) k := d.sq k d.kr (next_inf d.inf d.jump)
theorem t0 : (∅ : ZFSet.{u}) ∈ t := digits_sub d.digits d.inf (d.digits.mem 0)
theorem r0 : (∅ : ZFSet.{u}) ∈ r := digits_sub d.digits d.sing.1 (d.digits.mem 0)

theorem front_size (em : E ∈ N) (h : x ∈ r)
    (l : ∀ y ∈ r, Light N r E t y) (n : Nat) :
    Below N (payload r (front N O r E x) (num n)) t := by
  have W := d.space
  have xm := W.down d.rm h
  have m := front_mem W d.om d.rm em xm
  have pm (n : Nat) := payload_mem' W d.rm m (W.down d.om (d.digits.mem n))
  induction n with
  | zero =>
    have sm := singleton_mem W xm
    refine restrict_below W (pm 0) sm (tm d) ?_
      ⟨_,W.prod sm (singleton_mem W (empty_mem W d.rm)),?_,?_⟩
    · exact fun _ g => mem_singleton.mpr (zero_end (rel_pair.mp (payload_iff.mp g).2).2.2).symm
    · refine ⟨?_,?_⟩
      · intro z a
        obtain ⟨u,k,y,q,rfl⟩ := mem_prod.mp a
        exact pair_mem_prod.mpr ⟨k,(mem_singleton.mp q).symm ▸ t0 d⟩
      exact fun _ k => ⟨_,pair_mem_prod.mpr ⟨k,mem_singleton.mpr rfl⟩,
        fun _ w => mem_singleton.mp (pair_mem_prod.mp w).2⟩
    exact fun _ _ _ a b => (mem_singleton.mp (pair_mem_prod.mp a).1).trans
      (mem_singleton.mp (pair_mem_prod.mp b).1).symm
  | succ n ih =>
    have lm := lanes_mem W d.rm em (tm d)
    have sz := Regions.combine W d.ac (tm d) (tsq d) (pm n) ih d.rm lm
      (fun _ k => lanes_below d.toLimitBase em d.tr d.inf (payload_iff.mp k).1)
    refine restrict_below W (pm (n+1)) (collect_mem W d.rm (pm n) lm) (tm d) ?_ sz
    intro y k
    obtain ⟨yr,b⟩ := payload_iff.mp k
    obtain ⟨z,zr,p,q⟩ := peel W d.rm (rel_pair.mp b).2.2
    exact collect_iff.mpr ⟨yr,z,payload_iff.mpr ⟨zr,rel_pair.mpr ⟨d.digits.mem n,zr,p⟩⟩,
      rel_pair.mpr ⟨zr,yr,l _ zr,q⟩⟩

theorem patch_size (em : E ∈ N) (h : x ∈ r)
    (l : ∀ y ∈ r, Light N r E t y) : Below N (patch N O r E x) t := by
  have W := d.space
  rw [patch_union]
  refine Regions.combine W d.ac (tm d) (tsq d) d.om (identity_below W d.om
    (digits_sub d.digits d.inf)) d.rm (front_mem W d.om d.rm em (W.down d.rm h)) ?_
  intro i k
  obtain ⟨n,rfl⟩ := (d.digits.2 i).mp k
  exact front_size d em h l n
end MixedBV.Ground.Relative.Native.Signed.Fusion.Patches
end
