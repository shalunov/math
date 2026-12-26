import MBV.TailUnion
import MBV.TailCard
import MBV.TailSuccessor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {ρ b r : Cardinal.{u}} {α : Ordinal.{u}}
local notation "θ₀" => (α.card + ℵ₀)
local notation "B" => PosetRO P

/-- Small covers on all cardinals through b, with the printed uniform
bound b in the case that the b-by-exponent function bank fits in b. -/
theorem small_menu_bank (hp : RegularProtection P) (he : ℵ_ α = ρ)
    (ht : b < ρ) (hi : θ₀ ≤ r) (hr : r ≤ b)
    (fb : FunctionBank P (DeltaCount.Stage θ₀) (DeltaCount.Stage b) b)
    (X : Type u) (hx : #X ≤ b) : MenuBank P X r b := by
  have hθ : ℵ₀ ≤ θ₀ := self_le_add_left _ _
  have aux (a : Cardinal.{u}) (hab : a ≤ b) :
      ∀ Y : Type u, #Y = a → MenuBank P Y r b := by
    induction a using (wellFounded_lt : WellFounded ((· < ·) : Cardinal.{u} → Cardinal.{u} → Prop)).induction with
    | h a ih =>
      intro Y hY
      by_cases ha : a ≤ r
      · exact bank_whole (hθ.trans (hi.trans hr)) (hY.trans_le ha)
      have h : r < a := lt_of_not_ge ha
      by_cases hs : ∃ k, a = succ k
      · obtain ⟨k,hk⟩ := hs
        have reg : a.IsRegular := by
          have hk' := Order.lt_succ_iff.mp (h.trans_eq hk)
          rw [hk]
          exact isRegular_succ (hθ.trans (hi.trans hk'))
        exact bank_regular hp reg h hab hY
          (fun S hS => ih _ hS (hS.le.trans hab) S rfl)
      obtain ⟨S,hS,cov⟩ := split_limit he hi h (hab.trans_lt ht)
        (fun k hk => hs ⟨k,hk⟩) Y hY
      exact bank_of_pieces hθ hi hr fb S cov
        (fun i => ih _ (hS i) ((hS i).le.trans hab) (S i) rfl)
  exact aux _ hx X rfl

/-- A single Boolean choice of a menu from a bank. A family of these
choices need not be decided by a common strengthening. -/
theorem choose_menu {X : Type u} {M : DeltaCount.Stage b → X → B}
    {D : X → B} (cover : (⨆ j, ⨅ y, D y ⇨ M j y) = ⊤) :
    ∃ read : DeltaCount.Stage b → B, (⨆ j, read j) = ⊤ ∧
      (∀ j k, j ≠ k → Disjoint (read j) (read k)) ∧
      ∀ j y, read j ⊓ D y ≤ M j y := by
  obtain ⟨read,total,sub,dis⟩ := arbitrary_cover_partition _ cover
  exact ⟨read,total,dis,fun j y => le_himp_iff.mp ((sub j).trans (iInf_le _ y))⟩

/-- One bank per pool, fixed before any joint request. The witnesses
are a single tuple of name-valued choices valid on top. -/
theorem simultaneous_menus {I : Type u} (hp : RegularProtection P) (he : ℵ_ α = ρ)
    (w s : I → Cardinal.{u}) (ht : ∀ i, w i < ρ)
    (hi : ∀ i, θ₀ ≤ s i) (hr : ∀ i, s i ≤ w i)
    (fb : ∀ i, FunctionBank P (DeltaCount.Stage θ₀) (DeltaCount.Stage (w i)) (w i))
    (X : I → Type u) (hx : ∀ i, #(X i) ≤ w i) :
    ∃ M : ∀ i, DeltaCount.Stage (w i) → X i → B,
      (∀ i j, ShortMenu (s i) (M i j)) ∧
      ∀ D : ∀ i, X i → B, (∀ i, ShortMenu (s i) (D i)) →
        ∃ read : ∀ i, DeltaCount.Stage (w i) → B,
          (∀ i, (⨆ j, read i j) = ⊤) ∧
          (∀ i j k, j ≠ k → Disjoint (read i j) (read i k)) ∧
          ∀ i j y, read i j ⊓ D i y ≤ M i j y := by
  choose M hM cov using fun i =>
    small_menu_bank hp he (ht i) (hi i) (hr i) (fb i) (X i) (hx i)
  refine ⟨M,hM,?_⟩
  intro D hD
  choose read tot dis le using fun i => choose_menu (cov i _ (hD i))
  exact ⟨read,tot,dis,le⟩

#print axioms small_menu_bank
#print axioms simultaneous_menus
end MixedBV
end
