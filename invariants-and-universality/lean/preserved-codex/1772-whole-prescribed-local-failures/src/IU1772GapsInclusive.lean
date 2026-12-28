import IU1772GapsChain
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
variable {P : InternalForcing M} {G : Set P.Conditions}
theorem by_chain (B : GroundZF M) (g : Generic P G) (em : e ∈ M)
    (re : Regular M e) (te : t ∈ e) (nt : n ∈ t)
    (idx : Indexed M P.carrier) (cc : ChainCondition P e) :
    Regular (extension P G) e := by
  have W := ground_space P B
  have b := bounds_of_cc W (high_index W em re te nt) re te nt idx cc
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  refine remains_regular W (generic_space B g) em (sub em) re te nt b g ?_
  intro X m
  obtain ⟨R,rm,_,r⟩ := reading P B g (W.prod em em) m
  exact ⟨R,rm,r⟩

theorem move_agreement
    (agr : SequenceAgreement M Z N n) (rm : r ∈ M)
    (rz : Regular Z r) (ir : I ∈ r) (k : I ∈ n) :
    ¬ ∃ f ∈ N, Cofinal I r f := by
  rintro ⟨f,m,p⟩
  exact rz.2.2.2 _ ir ⟨_,(agr _ k _ rm _ p.1).mpr m,p⟩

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
include B hi lbl in
theorem inclusive_regular (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (sm : insert i i ∈ M) (inc : insert i i ⊆ D)
    (rm : r ∈ M) (rr : Regular M r) (s : e ⊆ r) :
    Regular (extension (b₀.left sm inc) (b₀.project sm inc '' G)) r := by
  have W := d₀.space
  obtain ⟨_,_,nt,te⟩ := d₀.true_labels hi lbl
  have idx := cut_index d₀ om o h b₀ sr sm inc
  have gen := b₀.project_generic sm inc g
  by_cases k : e = r
  · subst r
    exact by_chain B gen rm rr te.1 nt.1 idx (inclusive_cc hi d₀ om o lbl h b₀ sr f sm inc)
  have er := ord_cut te.2.1.1 rr.1.1 s k
  exact regular_lift B W gen rm rr er te.1 idx
    ⟨_,er,te.2.1.1,Heads.through d₀ om o hi lbl h b₀ sr f sm inc⟩

include B hi lbl in
theorem eta_regular (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) :
    Regular (extension b₀.forcing G) e := by
  have W := d₀.space
  obtain ⟨dn,rn,nt,te⟩ := d₀.true_labels hi lbl
  have j := next_index d₀ hi lbl
  have s := (rn.1.1.sub dn).1 _ j
  have m := W.down d₀.dom j
  obtain ⟨a,b,c,p⟩ := d₀.labels j
  have l := (spaced d₀ j p hi lbl (mem_insert _ _)).2.2
  have z := (at_cut d₀ om o j p B h b₀ sr f g m s).2.2.1
  have em := W.down d₀.bound lbl.2.2.1
  have re := ground_successor W h om o em (site_infinite d₀ hi lbl).2.1 te
  exact regular_agreement (generic_space B g)
    (ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g)
    (fun _ t => z _ ((d₀.ordinal.sub p.1).1 _ l _ t)) em re
    (inclusive_regular d₀ om o hi lbl B h b₀ sr f g m s em re (fun _ v => v))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
