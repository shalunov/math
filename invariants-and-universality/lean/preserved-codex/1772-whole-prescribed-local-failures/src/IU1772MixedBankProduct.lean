import IU1772MixedBankSites
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem mixed_product (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (h : Hyp M D L) (z : CollectionZF M) (hv : V ∈ M) (scale : Scale M D L V) :
    ∃ T E J X Y, ∃ d₀ : Data M D L V T E J X Y,
      ∃ O, ∃ om : O ∈ M, ∃ o : Digits O, O ⊆ L ∧
      ∃ A ∈ M, (∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A) ∧
      ∃ Ξ, Pow M (prod L (prod L L)) Ξ ∧ Indexed M (SiteFamily.pool X Y Ξ) ∧
      ∀ S ∈ M, S ⊆ D → ∃ J', Table M D L V S T E J' ∧
        ∃ F ∈ M,
          let Θ := SiteFamily.pool X Y Ξ
          let U := reservoir X Y
          let A₀ := Data.choices M D L V T E X Y
          let R₀ := Data.ordering M D L V T E X Y
          let ρ := rangeSet D U Θ
          let c := domain M D U A₀ S F Θ
          let r := order M D U R₀ S F Θ
          Family d₀.space (StationCode.code d₀.space om o) (D \ S) L V T E U A₀ R₀ O A F ∧
          ∃ b : Bank M D ρ c r,
            let P := b.forcing
            Greatest P (initialGraph D ρ S) ∧
            (∀ x, x ∈ P.carrier ↔ Valid M D ρ c x) ∧
            (∀ x y, pair x y ∈ P.orderCode ↔ Valid M D ρ c x ∧ Valid M D ρ c y ∧ Point D ρ r x y) ∧
            (∀ H, ∀ hh : H ∈ M, ∀ hs : H ⊆ D,
              Nonempty (Node P ≃o Node (b.left hh hs) × Node (b.right hh)) ∧
              ∀ G : Set P.Conditions, Generic P G → Generic (b.left hh hs) (b.project hh hs '' G)) ∧
            (∀ i, ∀ hi : i ∈ D, i ∈ S → Projects b hi D (d₀.bank.site hi)) ∧
            ∀ i, ∀ hi : i ∈ D, i ∉ S →
              ∀ n t e, Labels L V T E i n t e → ∀ hn : n ∈ M, ∀ ht : t ∈ M,
                ∀ Y', ∀ hy : Pow M (prod t t) Y',
                  let Q₀ := firstOrder d₀.space hn ht hy
                  let Q := together d₀.space (d₀.bank.site hi) Q₀
                  ∃ B₀ Ω R Γ, ∃ d : Iteration Q n t e R B₀ Ω Γ, Projects b hi i (Prefix.stage d d.em) := by
  have W := spaceFrom B down h.index
  obtain ⟨T,E,J,X,Y,d₀⟩ := Native.prepare W h.index h.bound h.singular.1.1.1 hv scale
  obtain ⟨O,om,o,l,A,am,lang,Ξ,sr,ix,u⟩ := families d₀ B h z
  refine ⟨T,E,J,X,Y,d₀,O,om,o,l,A,am,lang,Ξ,sr,ix,?_⟩
  intro S sm _
  obtain ⟨J',jm,j⟩ := W.selected h.index h.bound d₀.table.tau.1 d₀.table.tau.2.1 sm
  obtain ⟨F,fm,f⟩ := u S sm
  obtain ⟨b,top⟩ := assembled d₀ om o sm sr fm f
  refine ⟨J',⟨d₀.table.tau,d₀.table.eta,jm,j⟩,F,fm,f,b,top,
    fun _ => b.carrier_read,fun _ _ => b.order_read,fun _ hh hs =>
      ⟨⟨b.factor hh hs⟩,fun _ g => b.project_generic hh hs g⟩,
    fun _ hi si => to_stop d₀ hi b ix.1 si,?_⟩
  intro i hi out n t e lbl hn ht Y' hy Q₀ Q
  obtain ⟨B₀,Ω,R,Γ,d,_,pr⟩ := to_signed d₀ om o hi lbl hn ht hy b sr out f
  exact ⟨B₀,Ω,R,Γ,d,pr⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
end
