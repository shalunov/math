import IU1772GapsDrop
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
theorem drop_successor (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (rm : r ∈ M) (rr : Regular M r) (d : Drop (extension b₀.forcing G) r I)
    (u : I ∈ n) (k : Early L V T E i I) : ∃ j ∈ i, i = insert j j := by
  have W := d₀.space
  obtain ⟨dn,rn,_⟩ := d₀.true_labels hi lbl
  have od := rn.1.1.sub dn
  have oi := od.sub hi
  have ne : Nonvoid i := by
    by_contra bad
    have a : i = ∅ := (eq_empty _).mpr (fun _ v => bad ⟨_,v,rfl⟩)
    have z := ((Tails.initial d₀ om o B h b₀ sr f).2.2 n t e (a ▸ lbl)).2 _ g
    obtain ⟨p,m,hp⟩ := d.2.2.1
    exact rr.2.2.2 _ d.1 ⟨_,z.1 _ u _ rm _ m hp.1,hp⟩
  have stop : ¬ Limit i := by
    intro lim
    have im := W.down d₀.dom hi
    have sub : i ⊆ D := od.1 _ hi
    have ri := drop_length B g rm rr d
    obtain ⟨di,m⟩ := limit_size d₀ om o hi lbl h b₀ sr f im sub lim (W.down rm d.1) ri k
    obtain ⟨gp,_,a,_⟩ := at_cut d₀ om o hi lbl B h b₀ sr f g im sub
    have v := regular_lift B W gp rm rr d.1 di (cut_index d₀ om o h b₀ sr im sub)
      ⟨_,d.1,ri.1.1,m⟩
    exact move_agreement a rm v d.1 u d.2.2.1
  have ex : ∃ j ∈ i, ∀ x ∈ i, j ∉ x := by
    by_contra! y
    exact stop ⟨ne,y⟩
  obtain ⟨j,m,w⟩ := ex
  refine ⟨j,m,ZFSet.ext ?_⟩
  intro x
  rw [mem_insert_iff]
  exact ⟨fun q => (oi.2.2 _ q _ m).elim Or.inr (fun l => .inl (l.resolve_right (w _ q))),
    fun l => l.elim (fun q => q.symm ▸ m) (oi.1 _ m _)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
