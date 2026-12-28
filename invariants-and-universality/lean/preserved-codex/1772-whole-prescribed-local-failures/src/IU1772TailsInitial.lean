import IU1772TailsCuts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (om : O ∈ M) (o : Digits O)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A
local notation "Pool" => SiteFamily.pool X Y Ξ
local notation "V₁" => rangeSet D Res Pool
local notation "Y₁" => domain M D Res Allowed S F Pool
local notation "Z₁" => order M D Res Ord₀ S F Pool
variable (B : GroundZF M)
include B in
theorem initial (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F) :
    Indexed M b₀.forcing.carrier ∧ ∅ ∈ D ∧
      ∀ n t e, Labels L V T E ∅ n t e →
        ClosedAt b₀.forcing n ∧ ∀ G : Set b₀.forcing.Conditions, Generic b₀.forcing G →
          NoShort M (extension b₀.forcing G) n ∧ Regular (extension b₀.forcing G) n := by
  have W := d₀.space
  have s : D ⊆ D := fun _ a => a
  have idx : Indexed M b₀.forcing.carrier := cut_index d₀ om o h b₀ sr d₀.dom s
  obtain ⟨r,rl,_⟩ := h.singular.2
  obtain ⟨i,hi,n,nl,p,_⟩ := d₀.scale.1.2.2 _ rl
  obtain ⟨dn,rn⟩ := d₀.scale.1.2.1 _ hi _ nl p
  obtain ⟨k,⟨m,_,l⟩,_⟩ := (rn.1.1.sub dn).least (d := fun _ => True) ⟨_,hi,trivial⟩
  have u : k = ∅ := (eq_empty _).mpr (fun _ x => l _ x trivial)
  have a : ∅ ∈ D := u ▸ m
  refine ⟨idx,a,?_⟩
  intro n t e lbl
  have nm := W.down d₀.bound lbl.1
  have reg := (d₀.true_labels a lbl).2.1
  have cl : ClosedAt b₀.forcing n := segment d₀ om o h b₀ sr f d₀.dom s nm
    (fun j hj _ _ _ w => (tail_labels d₀ a lbl hj w (notMem_empty _)).1)
  refine ⟨cl,?_⟩
  intro G g
  have ns := no_short B nm reg.1.1 idx cl g
  exact ⟨ns,same_regular (generic_space B g)
    (ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g) ns nm reg⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
end
