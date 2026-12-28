import IU1772GapsInclusive
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Drop (N r I : ZFSet.{u}) := I ∈ r ∧ Cof N r I

theorem reg_or_drop (W : Space N) (rm : r ∈ N) (o : OrdinalSet r) :
    Regular N r ∨ ∃ I, Drop N r I := by
  by_cases h : ∃ j ∈ r, ∃ f ∈ N, Cofinal j r f
  · obtain ⟨j,l,m⟩ := h
    obtain ⟨I,k,a⟩ := minimal o l m
    exact .inr ⟨I,k,a⟩
  have s : Cof N r r := ⟨o,W.diagonal rm,fun _ l m => h ⟨_,l,m⟩⟩
  exact .inl ⟨cof_initial W rm rm s,s⟩

theorem drop_length {P : InternalForcing M} {G : Set P.Conditions}
    (B : GroundZF M) (g : Generic P G) (rm : r ∈ M) (rr : Regular M r)
    (d : Drop (extension P G) r I) : Regular M I := by
  have W := ground_space P B
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  have m := W.down rm d.1
  exact lower_regular W sub m (cofinal_regular (generic_space B g) (sub rm) rr.1.1 (sub m) d.2)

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
theorem drop_below (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (rm : r ∈ M) (rr : Regular M r) (d : Drop (extension b₀.forcing G) r I) :
    I ∈ L := by
  have W := d₀.space
  have ri := drop_length B g rm rr d
  rcases comparable ri.1.1 d₀.ordinal with v|v
  · exact ord_cut ri.1.1 d₀.ordinal v (fun e => not_regular h.singular (e ▸ ri))
  have l := ord_cut d₀.ordinal ri.1.1 v (fun e => not_regular h.singular (e.symm ▸ ri))
  obtain ⟨a,_,la,_,_,_,z⟩ := (ground_heads d₀ om o B h b₀ sr f).1
  have ia := next_below ri.1 la l
  have b : SmallIn M r b₀.forcing.carrier := by
    obtain ⟨u,k⟩ := z
    exact ⟨I,d.1,ri.1.1,_,k.1,⟨fun _ e => by
      obtain ⟨x,m,y,n,rfl⟩ := mem_prod.mp (k.2.1.1 e)
      exact pair_mem_prod.mpr ⟨m,ia n⟩,k.2.1.2⟩,k.2.2⟩
  have p := (Tails.initial d₀ om o B h b₀ sr f).1
  have reg := regular_lift B W g rm rr d.1 l p b
  exact (reg.2.2.2 _ d.1 d.2.2.1).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
