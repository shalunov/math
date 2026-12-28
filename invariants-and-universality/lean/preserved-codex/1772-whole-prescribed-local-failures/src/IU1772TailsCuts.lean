import IU1772TailsSegment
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
variable (hi : i ∈ D) (lbl : Labels L V T E i n t e)
variable (B : GroundZF M)
include B lbl in
theorem cuts (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F) :
    let im := d₀.space.down d₀.dom hi
    let sm := insert_mem d₀.space im im
    let Q := b₀.right im
    let R₁ := b₀.right sm
    ClosedAt Q n ∧ ClosedAt R₁ e ∧ Indexed M Q.carrier ∧ Indexed M R₁.carrier ∧
    ∀ G : Set b₀.forcing.Conditions, Generic b₀.forcing G →
      let cut := fun {H : ZFSet.{u}} (hm : H ∈ M) =>
        b₀.project (diff_mem b₀.space b₀.dom hm) (fun _ a => (mem_sdiff.mp a).1) '' G
      Generic Q (cut im) ∧ Generic R₁ (cut sm) ∧
      NoShort M (extension Q (cut im)) n ∧ NoShort M (extension R₁ (cut sm)) e := by
  intro im sm Q R₁
  have W := d₀.space
  have nm := W.down d₀.bound lbl.1
  have em := W.down d₀.bound lbl.2.2.1
  have x := (d₀.true_labels hi lbl).2.1.1.1
  have y := d₀.ordinal.sub lbl.2.2.1
  have d {H} (k : H ∈ M) := diff_mem W d₀.dom k
  have s {H : ZFSet.{u}} : D \ H ⊆ D := fun _ a => (mem_sdiff.mp a).1
  have q : ClosedAt Q n := by
    refine segment d₀ om o h b₀ sr f (d im) s nm ?_
    intro j u a b c l
    exact (tail_labels d₀ hi lbl (s u) l (mem_sdiff.mp u).2).1
  have r : ClosedAt R₁ e := by
    refine segment d₀ om o h b₀ sr f (d sm) s em ?_
    intro j u a b c l
    have m := (mem_sdiff.mp u).2
    have k := (tail_labels d₀ hi lbl (s u) l
      (fun k => m (mem_insert_of_mem _ k))).2 (fun k => m (mem_insert_iff.mpr (.inl k)))
    exact fun _ p => (d₀.ordinal.sub l.1).1 _ k _ p
  have a := cut_index d₀ om o h b₀ sr (d im) s
  have b := cut_index d₀ om o h b₀ sr (d sm) s
  refine ⟨q,r,a,b,?_⟩
  intro G g cut
  have p := b₀.project_generic (d im) s g
  have l := b₀.project_generic (d sm) s g
  exact ⟨p,l,no_short B nm x a q p,no_short B em y b r l⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
end
