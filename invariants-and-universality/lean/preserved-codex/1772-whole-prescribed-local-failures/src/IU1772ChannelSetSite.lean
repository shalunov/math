import IU1772ChannelSetChannels
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible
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
variable (cm : χ ∈ M) (lm : κ ∈ M) (sm : s ∈ M)
local notation "X₁" => bundle (Ψ j K C A₁)
local notation "φ₀" => StationCode.code (Data.space d₀) om o
local notation "Φ₀" => Statement (Data.space d₀) φ₀ (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) O A n t X₁ j χ (prod χ χ) κ s (prod e t) R₀

local notation "Cat" => Catalogue (Data.space d₀) φ₀ (InternalForcing.carrier P₀) (InternalForcing.orderCode P₀)
  (InternalForcing.carrier A₀) O A n t (bundle A₁) (InternalForcing.orderCode A₀) H₀ χ
  (prod χ χ) κ s (prod e t) R₀ B₀ e Ω S
include lbl B am cm lm sm in
theorem retrieved (h : Hyp M D L) (z : CollectionZF M)
    (ol : O ⊆ L) (lang : ∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A)
    (p : Capacity M n t e) (u : Fits M e D₁)
    (a : H₁ χ) (ns : NumbersFor M (P₀).carrier χ κ s)
    (pv : Pow M D₁ Ω) (b : IsFunc e (books M D₁ t) B₀)
    (Z : Code P₀) (rd : ReadsTable P₀ R₀ Z) (v : Cat)
    (je : j ∈ e) (ik : pair j K ∈ B₀) (co : C ∈ Ω) :
    ∃ N : Code P₀, wire M (prod t t) C S j = pull M (prod t t) C
        (lifted d₀.space P₀ Q₀ n t (heights P₀ B ht N)) ∧
      ∀ G : Set (P₀).Conditions, Generic P₀ G →
        let Np := extension P₀ G
        let U := sectionH Np χ
        Stable Np χ ∧ TrimRead P₀ G n t e (Z.get G) ∧ N.get G ∈ U ∧
          Chain M Np n t U (Z.get G) j (N.get G) ((filterSet P₀ G :: Ψ j K C A₁) ++ [Z.get G]) := by
  have W := d₀.space
  obtain ⟨Y₀,_,rfl,Y₁,_,d,F,fm,st,y⟩ := catalogue_at W φ₀ b v je ik co
  have k := (pair_mem_prod.mp (b.1 ik)).2
  have km := (books_iff.mp k).2.1
  obtain ⟨mc,sc⟩ := (pv.2 _).mp co
  have eq := (base_iff W ht (A₀).order_mem (host_mem W ht (A₀).carrier_mem) km mc).mp d
  subst Y₁
  let N := indexed W B fm (P := P₀) st
  have l := (lift_iff W B P₀ Q₀ hn ht N).mp y
  refine ⟨N,?_,fun _ g => at_coordinate d₀ hi lbl B hn ht hy om o am cm lm sm
    h z ol lang p u a ns je k mc sc Z rd fm st g⟩
  refine wire_eq W (A₀).carrier_mem (short_mem W hn (W.prod p.upper.tm (letters_mem W ht))) sc ?_
  intro a m b r
  rw [← l,fiber_iff,and_iff_right (pair_mem_prod.mpr ⟨m,r⟩)]
end MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
end
