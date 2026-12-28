import IU1772EventsPool
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Events
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


variable (d : Stock N r O t k Y Z)
include d

theorem tmem : t ∈ N := tm d.toCut
theorem kmem : k ∈ N := km d.toCut

theorem states_fit : Fits N k (states t Y Z) := by
  have W := d.space
  have t' := tmem d
  have k' := kmem d
  have sq := ksq d.toCut
  obtain ⟨_,m,i,_⟩ := count_tables W t' (tsq d.toCut) k' d.py d.pow
  have y : Fits N k Y := ⟨d.py.1,_,m,i⟩
  have b := power_inj W (W.prod t' (cards_mem W d.rm)) (W.prod t' t') d.pz d.py
    (times W t' t' (cards_mem W d.rm) t' (identity_below W t' (fun _ h => h)) d.labels)
  have z : Fits N k Z := ⟨d.pz.1,compose_injections W d.pz.1 d.py.1 k' b y.2⟩
  have a : Fits N k t := ⟨t',identity_below W t' (d.jump.2.1.1.1 _ d.jump.1)⟩
  exact a.prod W k' sq (y.prod W k' sq z)

theorem token_bound (br : b ∈ r) (ib : Infinite N b) (sub : k ⊆ b) :
    Fits N b (tokens b t Y Z) := by
  have W := d.space
  have bm := W.down d.rm br
  have a : Fits N b b := ⟨bm,identity_below W bm (fun _ h => h)⟩
  have z := states_fit d
  exact a.prod W bm (d.sq _ br ib)
    ⟨z.1,compose_injections W z.1 (kmem d) bm z.2 (identity_below W (kmem d) sub)⟩

theorem pool_fits : Fits N r (pool O r t Y Z) := by
  have W := d.space
  have a : Fits N r r := ⟨d.rm,identity_below W d.rm (fun _ h => h)⟩
  have z := states_fit d
  have l : Fits N r (states t Y Z) := ⟨z.1,compose_injections W z.1 (kmem d) d.rm z.2
    (identity_below W (kmem d) (d.sing.1.1.1.1 _ d.kr))⟩
  have v : Fits N r O := ⟨d.om,identity_below W d.om (digits_sub d.digits d.sing.1)⟩
  exact (v.prod W d.rm d.square a).prod W d.rm d.square (a.prod W d.rm d.square l)

theorem pool_mem : pool O r t Y Z ∈ N := (pool_fits d).1
theorem empty_in : (∅ : ZFSet.{u}) ∈ k :=
  d.jump.2.1.1.1 _ d.jump.1 _ (t0 d.toCut)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Events
end
