import IU1772RealizationInduced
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
theorem isolated_universal (h : Hyp M D L) (z : CollectionZF M)
    (d : Iteration A₀ n t e R B₀ Ω Γ) (b : Basis) :
    let Q := Prefix.stage d d.em
    ∃ H U : Code Q, ReadsTable Q (pull M (prod t t) Q.carrier H₀) H ∧
      ∀ G : Set Q.Conditions, Generic Q G →
        let N := extension Q G
        let T := Code.old B Q ht
        let I := Code.old B Q (singleton_mem d₀.space (empty_mem d₀.space ht))
        U.get G = openGraph t (H.get G) ∧ Universal N t (U.get G) ∧
          Minimum N .unrestricted t {∅} ∧ CodedMinimum B G .unrestricted T I ∧
            ∃ p ∈ G, Force Q p (Code.args T I) (minCode (ground_space Q B) .unrestricted) := by
  intro Q
  obtain ⟨H,U,r,q,v⟩ := every_name d₀ hi lbl B hn ht hy om o am ol lang h z d b
  refine ⟨H,U,r,?_⟩
  intro G g N T I
  obtain ⟨e,s⟩ := q G g
  have u := read_all U s (by
    intro X m
    obtain ⟨_,_,_,_,_,_,Z,p⟩ := v X
    exact ⟨Z,(p G g m).2⟩)
  exact ⟨e,u,for_one B ht g (H := U) u⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Realization
end
