import IU1772MixedBankProduct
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
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "Ψ" => Placement.enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e
local notation "R₀" => trimTable M (InternalForcing.carrier P₀) n t e
local notation "H₁" => Ample M L (InternalForcing.carrier P₀) (prod e t) (bundle A₁)

variable (om : O ∈ M) (o : Digits O) (am : A ∈ M)
variable (ol : O ⊆ L) (lang : ∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A)
local notation "φ₀" => StationCode.code (Data.space d₀) om o
local notation "Basis" => Anchored (Data.space d₀) φ₀ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t (bundle A₁)
  (InternalForcing.orderCode A₀) H₀ R₀ e B₀ Ω R

include lbl B am ol lang in
theorem actual_stations (h : Hyp M D L) (z : CollectionZF M)
    (d : Iteration A₀ n t e R B₀ Ω Γ) (b : Basis) :
    ∃ χ ∈ M, L ∈ χ ∧ Regular M χ ∧ ∃ Z : Code P₀, ReadsTable P₀ R₀ Z ∧
      ∀ j (je : j ∈ e), ∀ K, pair j K ∈ B₀ →
        let C := Prefix.stage d (d₀.space.down d.em je)
        ∃ N : Code P₀, wire M (prod t t) C.carrier R j = pull M (prod t t) C.carrier
          (lifted d₀.space P₀ Q₀ n t (heights P₀ B ht N)) ∧
          ∀ G : Set (P₀).Conditions, Generic P₀ G →
            let Np := extension P₀ G
            let U := sectionH Np χ
            Stable Np χ ∧ TrimRead P₀ G n t e (Z.get G) ∧ N.get G ∈ U ∧
              Chain M Np n t U (Z.get G) j (N.get G)
                ((filterSet P₀ G :: Ψ j K C.carrier A₁) ++ [Z.get G]) := by
  obtain ⟨_,_,rfl,χ,cm,a,κ,lm,s,sm,ns,_,_,rfl,v⟩ := b
  obtain ⟨c,_,_,_,u,_⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨Z,rd,_⟩ := prepared_rows d₀ hi lbl B h
  refine ⟨χ,cm,a.1,a.2.2.1,Z,rd,?_⟩
  intro j je K ik C
  have co := (d.power.2 C.carrier).mpr ⟨C.carrier_mem,bounded d (im := d₀.space.down d.em je)⟩
  exact retrieved d₀ hi lbl B hn ht hy om o am cm lm sm h z ol lang c u a ns
    d.power d.schedule.1 Z rd v je ik co
end MixedBV.Ground.Relative.Native.Signed.Fusion.Realization
end
