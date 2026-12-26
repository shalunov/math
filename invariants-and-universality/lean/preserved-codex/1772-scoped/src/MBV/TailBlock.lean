import MBV.TailSelection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {κ ρ k : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
    {d : ∀ i, Factor (A.ν i)}
    {gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a}

variable {P : Type u} [Preorder P] {θ c : Cardinal.{u}}
local notation "V" => DeltaCount.Stage
local notation "B" => PosetRO P

/-- The cardinal menu calculation of the bounded-block corollary.
One index selects all the menus, even at a limit cut. From c onward
the very same full menu suffices for every index. -/
def BlockMenuBound (P : Type u) [Preorder P] (θ c : Cardinal.{u}) : Prop :=
  ∀ (I : Type u) (q : I → Cardinal.{u}), Function.Injective q → (∀ i, θ < q i) →
    ∀ X : I → Type u, (∀ i, #(X i) ≤ c) →
      ∃ M : V c → ∀ i, X i → PosetRO P,
        (∀ j i, ShortMenu (q i) (M j i)) ∧
        (∀ i, c ≤ q i → ∀ j x, M j i x = ⊤) ∧
        ∀ D : ∀ i, X i → PosetRO P, (∀ i, ShortMenu (q i) (D i)) →
          (⨆ j, ⨅ i, ⨅ x, D i x ⇨ M j i x) = ⊤

private theorem short_full {X : Type u} {q : Cardinal.{u}} (hx : #X ≤ q) :
    ShortMenu q (fun _ : X => (⊤ : B)) := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def X (V q)).mp (hx.trans_eq (mk_ord_toType _).symm)
  refine ⟨fun i x => if e x = i then ⊤ else ⊥,?_,?_⟩
  · intro i x y ne
    dsimp only
    split_ifs with h h'
    · exact (ne (e.injective (h.trans h'.symm))).elim
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  · intro x
    exact top_unique (le_iSup_of_le (e x) (by simp))

/-- Specialize small covers to the actual spectrum of powers. At most
one rank of a list lies strictly between θ and c. At that successor
use the regular initial-segment step of small covers. -/
theorem block_profiles (hp : RegularProtection P) (hθ : ℵ₀ ≤ θ)
    (hc : θ < c) (hu : c ≤ succ (succ θ)) : BlockMenuBound P θ c := by
  classical
  intro I q inj lo X hx
  have unique (i : I) (h : q i < c) : q i = succ θ :=
    (Order.lt_succ_iff.mp (h.trans_le hu)).antisymm (succ_le_of_lt (lo i))
  have banks (i : I) : ∃ T : V c → X i → B,
      (∀ j, ShortMenu (q i) (T j)) ∧
      (c ≤ q i → ∀ j x, T j x = ⊤) ∧
      ∀ D : X i → B, ShortMenu (q i) D → (⨆ j, ⨅ x, D x ⇨ T j x) = ⊤ := by
    by_cases small : #(X i) ≤ q i
    · refine ⟨fun _ _ => ⊤,fun _ => short_full small,fun _ _ _ => rfl,?_⟩
      intro D _
      obtain ⟨z⟩ : Nonempty (V c) := mk_ne_zero_iff.mp
        ((mk_ord_toType _).trans_ne ((aleph0_pos.trans_le hθ).trans hc).ne')
      exact top_unique (le_iSup_of_le z (le_iInf fun _ => le_himp_iff.mpr le_top))
    have hq := lt_of_not_ge small
    have hqc := hq.trans_le (hx i)
    have eq : c = succ (q i) := (hu.trans_eq (congrArg succ (unique i hqc)).symm).antisymm
      (succ_le_of_lt hqc)
    have reg : c.IsRegular := eq.symm ▸ isRegular_succ (hθ.trans (lo i).le)
    have size := (hx i).antisymm (eq.trans_le (succ_le_of_lt hq))
    obtain ⟨M,hM,cov⟩ := bank_regular hp reg hqc le_rfl size
      (fun _ hs => bank_whole (hθ.trans hc.le) (Order.lt_succ_iff.mp (hs.trans_eq eq)))
    exact ⟨M,hM,fun h => (hqc.not_ge h).elim,cov⟩
  choose T ht full cov using banks
  refine ⟨fun j i => T i j,fun j i => ht i j,full,?_⟩
  intro D hd
  apply top_unique
  by_cases h : ∃ i, q i < c
  · obtain ⟨i,hi⟩ := h
    apply (cov i (D i) (hd i)).ge.trans
    apply iSup_mono
    intro j
    apply le_iInf
    intro k
    by_cases hk : q k < c
    · have e : k = i := inj ((unique k hk).trans (unique i hi).symm)
      subst k
      exact le_refl _
    apply le_iInf
    intro x
    dsimp only
    rw [full k (le_of_not_gt hk) j x]
    exact le_himp_iff.mpr le_top
  obtain ⟨z⟩ : Nonempty (V c) := mk_ne_zero_iff.mp
    ((mk_ord_toType _).trans_ne ((aleph0_pos.trans_le hθ).trans hc).ne')
  refine le_iSup_of_le z (le_iInf fun i => le_iInf fun x => ?_)
  dsimp only
  rw [full i (le_of_not_gt (fun e => h ⟨i,e⟩)) z x]
  exact le_himp_iff.mpr le_top

/-- On the very same product, for every block bound below the singular
cardinal, the printed body palette c = 2^θ supports these joint profiles. -/
theorem ProductConclusions.block_menus (pc : ProductConclusions A S d)
    (hκ : κ.IsSingular) (g : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hr : ρ.IsSingular) (hθ : ℵ₀ ≤ θ) (ht : θ < ρ) :
    ∃ c, θ < c ∧ c < ρ ∧ ExactPower (ProductOrder d) θ c ∧ BlockMenuBound (ProductOrder d) θ c := by
  have hp : RegularProtection (ProductOrder d) := by
    intro _ _ hψ hlt
    exact product_protects (A := A) hκ g d hψ hlt
  by_cases e : ∃ i, A.ν i = θ
  · obtain ⟨i,rfl⟩ := e
    have hc := (lt_succ (A.ν i)).trans (lt_succ _)
    exact ⟨_,hc,hr.isSuccLimit.succ_lt (hr.isSuccLimit.succ_lt ht),pc.powers.1 i,
      block_profiles hp hθ hc le_rfl⟩
  exact ⟨_,lt_succ _,hr.isSuccLimit.succ_lt ht,pc.powers.2 _ hθ (not_exists.mp e),
    block_profiles hp hθ (lt_succ _) (le_succ _)⟩

#print axioms short_full
#print axioms block_profiles
#print axioms ProductConclusions.block_menus
end MixedBV
end
