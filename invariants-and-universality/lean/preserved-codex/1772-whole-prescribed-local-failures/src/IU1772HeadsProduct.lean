import IU1772HeadsSmall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails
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
theorem ground_heads (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F) :
    (∃ a ∈ M, Next M L a ∧ Infinite M a ∧ Regular M a ∧
      PowerSize M L a ∧ Below M b₀.forcing.carrier a) ∧
    ∀ i, ∀ hi : i ∈ D, ∀ n t e, Labels L V T E i n t e →
      let im := d₀.space.down d₀.dom hi
      let sm := insert_mem d₀.space im im
      ∃ sub : i ⊆ D, ∃ k : insert i i ⊆ D,
        let Q := b₀.left im sub
        SmallIn M n Q.carrier ∧ ChainCondition Q n ∧
        Below M (b₀.left sm k).carrier e ∧
        ∀ G : Set b₀.forcing.Conditions, Generic b₀.forcing G →
          Regular (extension Q (b₀.project im sub '' G)) n := by
  have W := d₀.space
  obtain ⟨a,am,la,w⟩ := h.gch L h.bound h.singular.1
  refine ⟨⟨_,am,la,next_inf h.singular.1 la,ground_successor W h om o am h.singular.1 la,w,
    total_size d₀ om o h b₀ sr f la⟩,?_⟩
  intro i hi n t e lbl im sm
  obtain ⟨dn,rn,_⟩ := d₀.true_labels hi lbl
  have sub : i ⊆ D := (rn.1.1.sub dn).1 _ hi
  have k : insert i i ⊆ D := fun _ m => (mem_insert_iff.mp m).elim
    (fun e => e.symm ▸ hi) (fun u => sub u)
  have nm := W.down d₀.bound lbl.1
  have b := head_size d₀ om o hi lbl h b₀ sr f im sub
  exact ⟨sub,k,b,small_cc W nm rn.1 b,through d₀ om o hi lbl h b₀ sr f sm k,
    fun _ g => regular_lift B W (b₀.project_generic im sub g) nm rn dn hi
      (cut_index d₀ om o h b₀ sr im sub) b⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
end
