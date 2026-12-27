import WEnumeration
import WBijection
import WPartition
import WPreservation

/-!
# The fixed Cohen specialization

For the complete Boolean algebra of regular opens on the Cohen cube, we
construct actual graph names at Boolean value top. The quantifiers in
powerBijectionValue, smallerMap, wSurjective and wCofinal run over all
well-founded names. These calculations are in the ground universe.
-/

namespace FixedCardinal
open Cardinal EastonBV EastonBV.Name
universe u

noncomputable section

def WPower (B : Type u) [CompleteBooleanAlgebra B] (d c : Cardinal.{u}) : Prop :=
  ∃ F : Name B, powerBijectionValue c.ord d.ord F = ⊤

theorem cohen_power (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    WPower (Cohen.Algebra κ) ℵ₀ κ ∧ WPower (Cohen.Algebra κ) κ (2 ^ κ) := by
  obtain ⟨f,hf,hd,hs⟩ := cohen_reals hκ hp
  obtain ⟨g,hg,hj,ht⟩ := cohen_subsets hκ hp
  unfold WPower
  rw [ord_aleph0]
  exact ⟨graph_bijection f hf hd hs, graph_bijection g hg hj ht⟩

/-- The checked ordinals for ground cardinals and cofinalities cannot
be reduced, even by a graph and source ordinal given as arbitrary names. -/
structure Preserves (B : Type u) [CompleteBooleanAlgebra B] : Prop where
  card : ∀ c : Cardinal.{u},
    smallerMap (B := B) wSurjective (check (ordPreset c.ord)) (check (ordPreset c.ord)) = ⊥
  cof : ∀ o : Ordinal.{u},
    smallerMap (B := B) wCofinal (check (ordPreset o.cof.ord)) (check (ordPreset o)) = ⊥

theorem cohen_preserves (κ : Cardinal.{u}) : Preserves (Cohen.Algebra κ) := by
  have cc (A : Type u) (f : A → Cohen.Algebra κ) (hn : ∀ i, f i ≠ ⊥)
      (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j)) : Countable A :=
    Cohen.ccc f hn fun _ _ => hd _ _
  exact ⟨ccc_w_cardinal cc, ccc_w_cofinality cc⟩

structure CohenAt (κ θ : Cardinal.{u}) : Prop where
  small : θ < κ
  singular : κ.IsSingular
  limit : κ.IsStrongLimit
  cofinality : κ.ord.cof = ℵ₁
  theta : θ = ⨆ n : ℕ, (fun c : Cardinal.{u} => (2 : Cardinal) ^ c)^[n] κ.ord.cof
  omega_power : κ ^ ℵ₀ = κ
  chain : ∀ (A : Type u) (f : A → Cohen.Algebra κ), (∀ i, f i ≠ ⊥) →
    Pairwise (fun i j => Disjoint (f i) (f j)) → Countable A
  size : #(Cohen.Algebra κ) = κ
  partitions : #(Cohen.Partition κ κ.ord.ToType) = κ
  labels : #(Quotient (Cohen.fullEq κ)) = Cardinal.lift.{u+1} κ
  preservation : Preserves (Cohen.Algebra κ)
  continuum : WPower (Cohen.Algebra κ) ℵ₀ κ
  oldPower : WPower (Cohen.Algebra κ) κ (2 ^ κ)
  successor : WPower (Cohen.Algebra κ) κ (Order.succ κ)

theorem fixed_cohen (h : GCH.{u}) : CohenAt fixedK.{u} fixedTheta := by
  have hk := fixedK_uncountable.{u}.le
  have hw := fixedK_power h
  obtain ⟨ha,hb⟩ := cohen_power _ hk hw
  refine ⟨theta_lt, fixedK_singular, fixedK_strongLimit h, fixedK_cof, ?_, hw,
    fun _ f => Cohen.ccc f, Cohen.algebra_card hk hw, Cohen.partitions_card hk hw,
    Cohen.labelName_quotient_card hk hw, cohen_preserves _, ha, hb, ?_⟩
  · rw [fixedK_cof]
    exact theta_eq_iSup_iterates h
  · rwa [h _ hk] at hb

end
end FixedCardinal
