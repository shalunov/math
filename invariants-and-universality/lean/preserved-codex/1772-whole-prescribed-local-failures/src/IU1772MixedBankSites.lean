import IU1772MixedBankAssembly
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Projects (b₀ : Bank M D U A R) (hi : i ∈ D) (j : ZFSet.{u}) (P : InternalForcing M) :=
  Link U A R i j P ∧
    ∀ G : Set b₀.forcing.Conditions, Generic b₀.forcing G → Generic P (projection b₀ hi P j G)

theorem projects (b₀ : Bank M D U A R) (hi : i ∈ D) (P : InternalForcing M)
    (jm : j ∈ M) (l : Link U A R i j P) :
    Projects b₀ hi j P :=
  ⟨l,fun _ g => projection_generic b₀ hi P jm l g⟩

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
theorem to_stop (b₀ : Bank M D V₁ Y₁ Z₁) (km : Pool ∈ M) (si : i ∈ S) : Projects b₀ hi D P₀ :=
  projects b₀ hi P₀ d₀.dom (MixedBank.stopped (F := F) (K := Pool) (S := S) d₀.bank km hi si)

include lbl in
theorem to_signed (b₀ : Bank M D V₁ Y₁ Z₁) (sr : Pow M (prod L (prod L L)) Ξ) (out : i ∉ S) (f : Fam F) :
    ∃ B₀ Ω R Γ, ∃ d : Iteration A₀ n t e R B₀ Ω Γ,
      let Q := Prefix.stage d d.em
      From B₀ Ω R ∧ Projects b₀ hi i Q := by
  obtain ⟨b,v,r,g,d,p,k,u⟩ := recover d₀ hi lbl hn ht hy om o out f
  have W := d₀.space
  have km : Pool ∈ M := W.prod (W.prod d₀.res (W.prod d₀.supports.1 d₀.incidences.1)) sr.1
  have s : (Prefix.stage d d.em).carrier ⊆ Pool := fun _ m =>
    SiteFamily.enclosed d₀ hi lbl hn ht hy sr (bounded d (im := d.em) m)
  exact ⟨b,v,r,g,d,p,projects b₀ hi (Prefix.stage d d.em) (W.down d₀.dom hi)
    (continued (F := F) (K := Pool) (S := S) d₀.bank km hi out (Prefix.stage d d.em) s k u)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
end
