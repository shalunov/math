import IU1772GapsInitial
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
variable (B : GroundZF M)
include B in
theorem regular_iff (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) :
    Preserves M (extension b₀.forcing G) ↔ KeepsRegular M (extension b₀.forcing G) := by
  constructor
  · intro p r rm rr
    exact transferred p rm rr
  intro reg
  have W := d₀.space
  have W' := generic_space B g
  have s := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  obtain ⟨_,u,a⟩ := Tails.initial d₀ om o B h b₀ sr f
  obtain ⟨n,t,e,p⟩ := d₀.labels u
  have q := ((a _ _ _ p).2 _ g).1
  have nm := W.down d₀.bound p.1
  obtain ⟨dn,rn,_⟩ := d₀.true_labels u p
  refine ⟨fun _ m => ⟨keep_initial W h om o W' s reg nm
    (site_infinite d₀ u p).1 rn q m,ground_initial_of_initial b₀.forcing B g⟩,?_⟩
  intro r rm ro k m c
  rcases comparable c.1 rn.1.1 with v|v
  · exact same_cof s (fun _ l => q _ (v l)) rm c
  by_cases y : n = k
  · subst k
    exact same_cof s q rm c
  exact transfer_cof W W' s rm ro m c (reg k m (cofinal_regular W rm ro m c))
    (ord_cut rn.1.1 c.1 v y) dn

include B in
theorem preservation_test (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) :
    Preserves M (extension b₀.forcing G) ↔ (∀ i, i ∈ D → ∀ n t e, Labels L V T E i n t e →
      ∀ im : insert i i ∈ M, ∀ sub : insert i i ⊆ D,
        let Q := b₀.left im sub
        let Gq := b₀.project im sub '' G
        ∀ w : Code Q, ¬ Cofinal n t (w.get Gq)) := by
  rw [regular_iff d₀ om o B h b₀ sr f g]
  have W := d₀.space
  constructor
  · intro reg i hi n t e l im sub Q Gq w co
    obtain ⟨_,_,nt,_⟩ := d₀.true_labels hi l
    have m := W.down d₀.bound l.2.1
    have a := reg _ m (ground_successor W h om o m (site_infinite d₀ hi l).1 nt)
    have gp := b₀.project_generic im sub g
    have u := subset_lift B g gp (cut_filter b₀ im sub B g)
      (W.prod (W.down m nt.1) m) (w.mem Gq) co.1.1
    exact a.2.2.2 _ nt.1 ⟨_,u,co⟩
  intro no r rm rr
  have s := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  rcases reg_or_drop (generic_space B g) (s rm) rr.1.1 with z|⟨I,d⟩
  · exact z
  obtain ⟨i,k,n,t,e,l,_,_,im,sub,_,w,c⟩ := drop_exact d₀ om o B h b₀ sr f g rm rr d
  exact (no i k _ _ _ l im sub w c).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Gaps
end
