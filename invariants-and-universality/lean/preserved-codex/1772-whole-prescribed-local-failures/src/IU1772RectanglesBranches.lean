import IU1772RectanglesExact
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps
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
theorem stopped_regular (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (si : i ∈ S) :
    Regular (extension b₀.forcing G) t := by
  have p := to_stop d₀ hi b₀ (pool_index d₀.space h d₀.supports d₀.incidences sr).1 si
  exact (exact_tau d₀ om o hi lbl B h b₀ sr f g _ d₀.dom p).mpr
    (thinning d₀ hi lbl (p.2 G g) B h).1

variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "P₀" => Bank.site (Data.bank d₀) hi

local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀
local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "R₀" => trimTable M (InternalForcing.carrier P₀) n t e
local notation "From" => Anchored (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t (bundle A₁)
  (InternalForcing.orderCode A₀) H₀ R₀ e

include B hi lbl in
theorem branches (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) :
    (i ∈ S → Regular (extension b₀.forcing G) t) ∧
    (i ∉ S → ∃ B₀ Ω R Γ, ∃ d : Iteration A₀ n t e R B₀ Ω Γ,
      let Q := Prefix.stage d d.em
      let Gq := MixedBank.projection b₀ hi Q i G
      let N := extension Q Gq
      From B₀ Ω R ∧ MixedBank.Projects b₀ hi i Q ∧ Generic Q Gq ∧
        (Regular (extension b₀.forcing G) t ↔ Regular N t) ∧
        (Regular (extension b₀.forcing G) t ↔ Preserves M N) ∧
        (Regular (extension b₀.forcing G) t ↔ ¬ Below N t n) ∧
        (Regular (extension b₀.forcing G) t ↔ ¬ Forbidden B Q Gq)) := by
  refine ⟨stopped_regular d₀ om o hi lbl B h b₀ sr f g,?_⟩
  intro out
  obtain ⟨b,v,r,w,d,a,p⟩ := to_signed d₀ om o hi lbl hn ht hy b₀ sr out f
  have gp := p.2 G g
  obtain ⟨c,_,_⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨_,_,nt,te⟩ := d₀.true_labels hi lbl
  obtain ⟨s,cl,cc,_⟩ := every_stage d₀ hi lbl hn ht hy h d d.em (fun _ l => l) d.ord
  have k := exact_tau d₀ om o hi lbl B h b₀ sr f g _ (d₀.space.down d₀.dom hi) p
  have l := k.trans (reduces B h c nt te s cl cc gp).symm
  exact ⟨b,v,r,w,d,a,p,gp,k,l,k.trans (collapse_iff B h c nt gp),l.trans (preservation_iff B gp)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
end
