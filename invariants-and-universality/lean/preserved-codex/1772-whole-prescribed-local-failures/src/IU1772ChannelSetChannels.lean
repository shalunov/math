import IU1772ChannelSetCollect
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
theorem available (h : Hyp M D L) (z : CollectionZF M)
    (p : Capacity M n t e) (fit : Fits M e (A₀).carrier)
    (pv : Pow M D₁ Ω) (bm : B₀ ∈ M) (b : IsFunc e (books M D₁ t) B₀) :
    ∃ R ∈ M, Catalogue d₀.space φ₀ (P₀).carrier (P₀).orderCode (A₀).carrier O A n t
      (bundle A₁) (A₀).orderCode H₀ χ (prod χ χ) κ s (prod e t) R₀ B₀ e Ω R := by
  have W := d₀.space
  have a₁ : bundle A₁ ∈ M := bundle_mem W
    (ground_inputs d₀ hi lbl hn ht hy (empty_book (U := D₁) W ht)) (empty_mem W ht)
  have em := p.upper.tm
  have hm : H₀ ∈ M := host_mem W ht (A₀).carrier_mem
  have u := p.join W (p.join W (p.mid W) (p.mid W)) fit
  have ix := indexed_below W (p.index W) u.1 u.2
  refine offer_table W B φ₀ h o (P₀).carrier_mem (P₀).order_mem (A₀).carrier_mem om am hn ht
    a₁ (A₀).order_mem hm cm (W.prod cm cm) lm sm (W.prod em ht)
    (trimTable_mem W (P₀).carrier_mem hn ht em) bm em pv.1 ix ?_
  intro x m
  obtain ⟨j,je,C,co,rfl⟩ := mem_prod.mp m
  obtain ⟨K,ik,_⟩ := b.2 _ je
  have k := (pair_mem_prod.mp (b.1 ik)).2
  have km := (books_iff.mp k).2.1
  have mc := W.down pv.1 co
  have jm := W.down em je
  obtain ⟨F,fm,d⟩ := Admissible.entry d₀ hi lbl B hn ht hy om o am cm lm sm z p je k mc
  let N := indexed W B fm (P := P₀) d
  have v := (heights_read P₀ B ht N).1
  exact ⟨_,lifted_mem W P₀ Q₀ hn ht v,rel_sub,split_iff.mpr
    ⟨jm,mc,K,km,ik,_,config_mem W ht a₁ (A₀).order_mem hm jm km mc,
      (base_iff W ht (A₀).order_mem hm km mc).mpr rfl,F,fm,d,
      (lift_iff W B P₀ Q₀ hn ht N).mpr rfl⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
end
