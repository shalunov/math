import IU1772CanopySize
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


structure OpenBand (N r O t k c : ZFSet.{u}) : Prop extends PaletteBound.Cut N r O t k where
  cr : c ∈ r
  tc : t ∈ c
  rc : Regular N c

variable (d : OpenBand N r O t k c)
include d

theorem cmem : c ∈ N := d.space.down d.rm d.cr
theorem oc : O ∈ c := by
  by_cases h : O = t
  · exact h.symm ▸ d.tc
  exact d.rc.1.1.1 _ d.tc _ (ord_cut d.digits.1 d.inf.1.1 (digits_sub d.digits d.inf) h)

theorem common (ic : i ∈ c) (jc : j ∈ c) :
    ∃ a ∈ c, Infinite N a ∧ Below N i a ∧ Below N j a := by
  have W := d.space
  have o := d.rc.1.1
  have cm := cmem d
  have big {u} (uc : u ∈ c) : ∃ a ∈ c, Infinite N a ∧ Below N u a := by
    have um := W.down cm uc
    obtain ⟨a,ac,init,f,m,l,_⟩ := cardinalize W cm ⟨d.rc.1,fun h =>
      d.inf.2 ⟨d.inf.1.1,h.2.2 _ d.tc,fun _ k => h.2.2 _ (o.1 _ d.tc _ k)⟩⟩ um
        ⟨_,uc,identity_below W um (fun _ k => k)⟩
    by_cases fin : FiniteOrdinal a
    · obtain ⟨n,rfl⟩ := finite_digit fin
      have at' := digits_sub d.digits d.inf (d.digits.mem n)
      exact ⟨_,d.tc,d.inf,compose_injections W um (W.down cm ac) (tm d.toCut) ⟨_,m,l⟩
        (identity_below W (W.down cm ac) (d.inf.1.1.1 _ at'))⟩
    exact ⟨_,ac,⟨init,fin⟩,_,m,l⟩
  rcases o.2.2 _ ic _ jc with h|h|h
  · obtain ⟨a,l,p,g⟩ := big jc
    exact ⟨_,l,p,restrict_below W (W.down cm ic) (W.down cm jc) (W.down cm l)
      (o.2.1 _ jc _ h) g,g⟩
  · subst j
    obtain ⟨a,l,p,g⟩ := big ic
    exact ⟨_,l,p,g,g⟩
  obtain ⟨a,l,p,g⟩ := big ic
  exact ⟨_,l,p,g,restrict_below W (W.down cm jc) (W.down cm ic) (W.down cm l)
    (o.2.1 _ ic _ h) g⟩

theorem sum_rows (im : I ∈ N) (sm : SmallIn N c I) (um : U ∈ N) (hm : H ∈ N)
    (rows : ∀ i ∈ I, SmallIn N c (payload U H i)) : SmallIn N c (collect U I H) := by
  have W := d.space
  have cm := cmem d
  have o := d.rc.1.1
  have v := two um hm
  have m := relation W im cm v (fun i j => ∃ X ∈ N, X = payload U H i ∧ Below N X j)
    (Test.ex ((payloadTest W (parameter v 0).up.up.up (parameter v 1).up.up.up
      Slot.new.up.up Slot.new).and (Test.Below W Slot.new Slot.new.up)))
  have all (i) (h : i ∈ I) : ∃ j ∈ c, ∃ X ∈ N, X = payload U H i ∧ Below N X j := by
    obtain ⟨j,jc,_,g⟩ := rows _ h
    exact ⟨j,jc,_,payload_mem' W um hm (W.down im h),rfl,g⟩
  obtain ⟨F,fm,fn,v⟩ := internal_choice W d.ac im cm m all
  obtain ⟨j,jc,g⟩ := press W cm (d.ac _ cm) o d.rc.2 ⟨_,d.tc⟩ im sm fm
    (fun _ _ _ _ _ _ => single_value fn)
  obtain ⟨i,ic,_,w⟩ := sm
  obtain ⟨a,ac,l,p,q⟩ := common d ic jc
  have am := W.down cm ac
  refine ⟨_,ac,l.1.1,Regions.combine W d.ac am (d.sq _ (d.sing.1.1.1.1 _ d.cr _ ac) l)
    im (compose_injections W im (W.down cm ic) am w p) um hm ?_⟩
  intro x h
  obtain ⟨b,e,_⟩ := fn.2 _ h
  obtain ⟨_,m,rfl,u⟩ := v _ _ e
  have bc := (pair_mem_prod.mp (fn.1 e)).2
  have bj := g x h b bc e
  exact compose_injections W m (W.down cm bc) am u
    (restrict_below W (W.down cm bc) (W.down cm jc) am (o.2.1 _ jc _ bj) q)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
end
