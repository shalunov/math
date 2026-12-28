import IU1772RealizationLaw
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Realization
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y)
variable (B : GroundZF M) (om : O ∈ M) (o : Digits O) (am : A ∈ M)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Loc" => Location (Data.space d₀) φ L V T E Res Allowed Ord₀ O A
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A
local notation "Pool" => SiteFamily.pool X Y Ξ
local notation "V₁" => rangeSet D Res Pool
local notation "Y₁" => domain M D Res Allowed S F Pool
local notation "Z₁" => order M D Res Ord₀ S F Pool
variable (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀
local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "R₀" => trimTable M (InternalForcing.carrier P₀) n t e
local notation "From" => Anchored (Data.space d₀) φ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t (bundle A₁)
  (InternalForcing.orderCode A₀) H₀ R₀ e
variable (ol : O ⊆ L) (lang : ∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A)
include lbl B am ol lang in
theorem site_results (h : Hyp M D L) (z : CollectionZF M)
    (b₀ : Bank M D V₁ Y₁ Z₁) (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F) :
    (i ∈ S → MixedBank.Projects b₀ hi D P₀ ∧ Fits M e (P₀).carrier ∧ ClosedAt P₀ n ∧
      ChainCondition P₀ e ∧
      ∀ G : Set b₀.forcing.Conditions, Generic b₀.forcing G →
        let Gp := MixedBank.projection b₀ hi P₀ D G
        let N := extension P₀ Gp
        Preserves M N ∧ ¬ Forbidden B P₀ Gp ∧ Law N n t e ∧ SingularLaw N ∧ Next N n t ∧ Next N t e) ∧
    (i ∉ S → ∃ B₀ Ω R Γ, ∃ d : Iteration A₀ n t e R B₀ Ω Γ,
      let Q := Prefix.stage d d.em
      From B₀ Ω R ∧ MixedBank.Projects b₀ hi i Q ∧ Fits M e Q.carrier ∧ ClosedAt Q n ∧
      ChainCondition Q e ∧
      ∃ U : Code Q, ∀ G : Set b₀.forcing.Conditions, Generic b₀.forcing G →
        let Gq := MixedBank.projection b₀ hi Q i G
        let N := extension Q Gq
        Universal N t (U.get Gq) ∧ Minimum N .unrestricted t {∅} ∧
        Law N n t e ∧ SingularLaw N ∧ NoShort M N n ∧ Regular N n ∧ Regular N e ∧ OldClub M N e ∧
        (Preserves M N ↔ ¬ Below N t n) ∧ ((¬ Forbidden B Q Gq) ↔ ¬ Below N t n)) := by
  constructor
  · intro si
    have W := d₀.space
    have km : Pool ∈ M := W.prod (W.prod d₀.res (W.prod d₀.supports.1 d₀.incidences.1)) sr.1
    have p := to_stop d₀ hi b₀ km si
    obtain ⟨c,s,_⟩ := bank_size d₀ hi lbl hn ht hy h
    exact ⟨p,s,site_closed d₀ hi lbl h,stopped_cc d₀ hi lbl h c,fun _ g =>
      (site_singulars d₀ hi lbl B hn ht hy h z).2.1 _ (p.2 _ g)⟩
  intro out
  obtain ⟨b,v,r,w,d,a,p⟩ := to_signed d₀ om o hi lbl hn ht hy b₀ sr out f
  obtain ⟨s,cl,cc,_⟩ := every_stage d₀ hi lbl hn ht hy h d d.em (fun _ l => l) d.ord
  obtain ⟨_,U,_,u⟩ := isolated_universal d₀ hi lbl B hn ht hy om o am ol lang h z d a
  refine ⟨b,v,r,w,d,a,p,s,cl,cc,U,?_⟩
  intro G g Gq N
  have q := p.2 G g
  obtain ⟨_,un,mn,_⟩ := u Gq q
  obtain ⟨k,l,ns,rn,re,oe,y,y',_⟩ := isolated_law d₀ hi lbl B hn ht hy h z d Gq q
  exact ⟨un,mn,k,l,ns,rn,re,oe,y,y'⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Realization
end
