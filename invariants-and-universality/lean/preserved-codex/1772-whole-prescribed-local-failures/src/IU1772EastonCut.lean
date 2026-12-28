import IU1772EastonAgreement
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads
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
include B hi lbl in
theorem at_cut (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (im : i ∈ M) (sub : i ⊆ D) :
    let N := extension b₀.forcing G
    let Q := b₀.left im sub
    let Gq := b₀.project im sub '' G
    let Z := extension Q Gq
    Generic Q Gq ∧ Regular N n ∧ SequenceAgreement M Z N n ∧ SubsetAgreement M Z N n ∧
      ∀ I ∈ n, ∀ Y ∈ M, ∀ a ∈ N, IsFunc I Y a → ∃ w : Code Q, w.get Gq = a := by
  intro N Q Gq Z
  have W := d₀.space
  obtain ⟨dn,rn,_⟩ := d₀.true_labels hi lbl
  obtain ⟨cl,_,idx,_⟩ := cuts d₀ om o hi lbl B h b₀ sr f
  have sm := head_size d₀ om o hi lbl h b₀ sr f im sub
  have hn := indexed_part W (base_index W h) d₀.ordinal lbl.1
  have gen := b₀.project_generic im sub g
  have reg := regular_lift B W gen hn.1 rn dn hi (cut_index d₀ om o h b₀ sr im sub) sm
  obtain ⟨a,b,k⟩ := distributivity b₀ im sub B h hn rn sm idx cl g dn hi
  exact ⟨gen,k reg,a,b,fun _ u _ ym _ fm fn =>
    head_name b₀ im sub B h hn rn sm idx cl g u ym fm fn⟩

include d₀ hi lbl in
theorem next_index : insert i i ∈ D := by
  obtain ⟨dn,rn,_,_⟩ := d₀.true_labels hi lbl
  have od := rn.1.1.sub dn
  obtain ⟨j,hj,x,xl,k,l⟩ := d₀.scale.1.2.2 _ lbl.1
  obtain ⟨y,b,c,v⟩ := d₀.labels hj
  have e := (d₀.scale.1.1.2 _ hj).unique k v.2.2.2.1
  subst x
  have ij : i ∈ j := by
    rcases od.2.2 i hi j hj with p|p|p
    · exact p
    · subst j
      have eq := (d₀.scale.1.1.2 _ hi).unique lbl.2.2.2.1 k
      exact (mem_irrefl _ (eq ▸ l)).elim
    exact (mem_asymm l (spaced d₀ hi lbl hj v p).1).elim
  obtain ⟨s,m,p⟩ := ordinal_step od hi ⟨j,hj,ij⟩
  have a : insert i i = s := ZFSet.ext fun _ => mem_insert_iff.trans
    ⟨fun h => h.elim (fun e => e.symm ▸ p.1) (p.2.1 _),fun w => (p.2.2 _ w).symm⟩
  exact a.symm ▸ m
end MixedBV.Ground.Relative.Native.Signed.Fusion.Easton
end
