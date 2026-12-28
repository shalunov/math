import IU1712Result
import IU1772MixedBankSites
/-! The carrier and order of the two full products, with the factor maps
for the filters which actually give the ordinary extensions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion Uniform MixedBank
variable {M D L V T E J X Y O A S F Ξ : ZFSet.{u}}

section
variable (d : Data M D L V T E J X Y) (om : O ∈ M) (o : Digits O)
local notation "U₀" => Native.reservoir X Y
local notation "A₀" => Data.choices M D L V T E X Y
local notation "R₀" => Data.ordering M D L V T E X Y
local notation "Θ" => SiteFamily.pool X Y Ξ
local notation "ρ" => rangeSet D U₀ Θ
local notation "C₀" => domain M D U₀ A₀ S F Θ
local notation "R₁" => MixedBank.order M D U₀ R₀ S F Θ

def ProductOrderCode (d : Data M D L V T E J X Y) (om : O ∈ M) (o : Digits O)
    (A Ξ S : ZFSet.{u}) (P : InternalForcing M) :=
  ∃ F ∈ M,
    let K := SiteFamily.pool X Y Ξ
    let U := Native.reservoir X Y
    let allowed := Data.choices M D L V T E X Y
    let ordering := Data.ordering M D L V T E X Y
    let B := rangeSet D U K
    let C := domain M D U allowed S F K
    let R := MixedBank.order M D U ordering S F K
    SiteFamily.Family d.space (StationCode.code d.space om o) (D \ S) L V T E U allowed ordering O A F ∧
    ∃ b : Bank M D B C R, P = b.forcing ∧
      Greatest P (initialGraph D B S) ∧
      (∀ x, x ∈ P.carrier ↔ Valid M D B C x) ∧
      (∀ x y, pair x y ∈ P.orderCode ↔ Valid M D B C x ∧ Valid M D B C y ∧ Point D B R x y) ∧
      (∀ i, ∀ hi : i ∈ D, i ∈ S → Projects b hi D (d.bank.site hi)) ∧
      ∀ i, ∀ hi : i ∈ D, i ∉ S →
        ∀ n t e, Labels L V T E i n t e → ∀ hn : n ∈ M, ∀ ht : t ∈ M,
          ∀ Y', ∀ hy : Pow M (prod t t) Y',
            let Q := together d.space (d.bank.site hi) (firstOrder d.space hn ht hy)
            ∃ B₀ Ω R' Γ, ∃ u : Prefix.Iteration Q n t e R' B₀ Ω Γ, Projects b hi i (Prefix.stage u u.em)

theorem identify (sr : Pow M (prod L (prod L L)) Ξ) (ix : Indexed M Θ)
    (fm : F ∈ M) (f : SiteFamily.Family d.space (StationCode.code d.space om o)
      (D \ S) L V T E U₀ A₀ R₀ O A F)
    (b : Bank M D ρ C₀ R₁) (top : Greatest b.forcing (initialGraph D ρ S)) :
    ProductOrderCode d om o A Ξ S b.forcing := by
  refine ⟨F,fm,f,b,rfl,top,fun _ => b.carrier_read,fun _ _ => b.order_read,
    fun _ hi si => to_stop d hi b ix.1 si,?_⟩
  intro i hi out n t e lbl hn ht Y' hy Q
  obtain ⟨B₀,Ω,R,Γ,u,_,pr⟩ := to_signed d om o hi lbl hn ht hy b sr out f
  exact ⟨B₀,Ω,R,Γ,u,pr⟩
end

/-- No countability restriction on the construction of the actual orders
or on the joint calculation for any two supplied genuine filters. For a
countable ground the filters exist through any prescribed conditions. -/
def Products (B : GroundZF M) (h : Hyp M D L) (b : V ∈ M) (a : ZFSet.{u}) :=
  ∃ T E J X Y, ∃ d : Data M D L V T E J X Y,
  ∃ O, ∃ om : O ∈ M, ∃ o : Digits O, O ⊆ L ∧
  ∃ A ∈ M, (∀ N : ZFSet.{u}, Space N → M ⊆ N → Uniformity.Language N O A) ∧
  ∃ Ξ, Pow M (prod L (prod L L)) Ξ ∧ Indexed M (SiteFamily.pool X Y Ξ) ∧
  ∃ J₀ J₁, ∃ l : Table M D L V ∅ T E J₀, ∃ r : Table M D L V D T E J₁,
  ∃ P Q : InternalForcing M, ProductOrderCode d om o A Ξ ∅ P ∧ ProductOrderCode d om o A Ξ D Q ∧
    (∀ G : Set P.Conditions, Generic P G → ∀ H : Set Q.Conditions, Generic Q H →
      Result B h b l r a O P Q G H) ∧
    (Countable ↥M → DenseDisplay B h.index b l.selected.1 P ∧
      DenseDisplay B h.index b r.selected.1 Q ∧
      ∀ p : P.Conditions, ∀ q : Q.Conditions,
        ∃ G : Set P.Conditions, ∃ H : Set Q.Conditions, p ∈ G ∧ q ∈ H ∧ Result B h b l r a O P Q G H)

end IU1712.Pairing
end
