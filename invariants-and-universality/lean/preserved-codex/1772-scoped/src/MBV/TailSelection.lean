import MBV.TailTransport
import MBV.TailPools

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
variable {α : Ordinal.{u}} {P : Type u} [Preorder P]
local notation "χ" => (α.card + ℵ₀)
local notation "V" => DeltaCount.Stage

/-- The same cutoff supplies the small menus, exact bottom sets, address
injections, and description counts for every later successor. -/
def MenuTail (P : Type u) [Preorder P] (ρ θ k : Cardinal.{u}) : Prop :=
  ∀ b : Cardinal.{u}, k ≤ b → b < ρ → (∃ a, b = succ a) →
    FunctionBank P (V θ) (V b) b ∧ EntryMenus P θ b ∧
    ∀ I X : Type u, #I ≤ θ → #X ≤ b → Nonempty X → FunctionBank P I X b

theorem TailFunctions.menu_tail (tf : TailFunctions P) (hp : RegularProtection P)
    (hr : ρ.IsSingular) (he : ℵ_ α = ρ) (hθ : χ < ρ) :
    ∃ t < ρ, χ ≤ t ∧ MenuTail P ρ χ (succ t) := by
  obtain ⟨r,hr',fb⟩ := tf ρ hr χ (self_le_add_left _ _) hθ
  refine ⟨max χ r,max_lt hθ hr',le_max_left _ _,?_⟩
  rintro _ hk hb ⟨a,rfl⟩
  have ha : max χ r ≤ a := Order.lt_succ_iff.mp ((lt_succ _).trans_le hk)
  have ia : ℵ₀ ≤ a := (self_le_add_left _ _).trans ((le_max_left _ _).trans ha)
  have f := fb a ((le_max_right _ _).trans ha) hb
  refine ⟨f,entry_menus hp he hb (((le_max_left _ _).trans ha).trans (le_succ _))
    (isRegular_succ ia) f,?_⟩
  intro I X hi hx hne
  exact menu_vectors (ia.trans (le_succ _)) f hi hx

theorem MenuTail.banks {θ : Cardinal.{u}} (mt : MenuTail P ρ θ k)
    (i : CardTail ρ k true) :
    FunctionBank P (V θ) (V (entry i)) (entry i) :=
  (mt _ i.property.1 i.property.2.1 (i.property.2.2 rfl)).1

/-- Every request across all ranks and all entries in any family can be
made at once, with the menu banks chosen before the requests. -/
theorem MenuTail.joint (mt : MenuTail P ρ χ k) (hp : RegularProtection P) (he : ℵ_ α = ρ)
    {I : Type u} (b : I → CardTail ρ k true) (r : I → Cardinal.{u})
    (lo : ∀ i, χ ≤ r i) (hi : ∀ i, r i ≤ entry (b i))
    (X : I → Type u) (hx : ∀ i, #(X i) ≤ entry (b i)) :
    ∃ M : ∀ i, V (entry (b i)) → X i → PosetRO P,
      (∀ i j, ShortMenu (r i) (M i j)) ∧
      ∀ D : ∀ i, X i → PosetRO P, (∀ i, ShortMenu (r i) (D i)) →
        ∃ read : ∀ i, V (entry (b i)) → PosetRO P,
          (∀ i, (⨆ j, read i j) = ⊤) ∧
          (∀ i j l, j ≠ l → Disjoint (read i j) (read i l)) ∧
          ∀ i j y, read i j ⊓ D i y ≤ M i j y :=
  simultaneous_menus hp he (fun i => entry (b i)) r (fun i => (b i).property.2.1)
    lo hi (fun i => mt.banks (b i)) X hx

/-- The coordinate families attain the minimum on both kinds of tail,
on the same successor cutoff as the two pool selections. -/
def TailMinimum (P : Type u) [Preorder P] (ρ θ k : Cardinal.{u}) : Prop :=
  MenuTail P ρ θ k ∧
  PoolCover P PUnit.{u+1} ρ θ k ⊤ ∧
  ∀ c : PosetRO P, c ≠ ⊥ → poolNumber ρ θ c = 1 ∧
    ∀ s : Bool, ∃ J : Type u, #J = tailNumber ρ s c ∧ TupleCover P J (@entry ρ k s) c

theorem Mixed.common_cut (h : Mixed A S gch d) (hκ : κ.IsSingular)
    (tf : TailFunctions (ProductOrder d)) (hr : ρ.IsSingular)
    (he : ℵ_ α = ρ) (hθ : χ < ρ) :
    ∃ t < ρ, χ ≤ t ∧ succ t < ρ ∧ TailMinimum (ProductOrder d) ρ χ (succ t) ∧
      (¬BadCofinal A S ρ → ∀ s : Bool, TupleCover (ProductOrder d) PUnit.{u+1} (@entry ρ (succ t) s) ⊤) := by
  classical
  have hp : RegularProtection (ProductOrder d) :=
    by intro _ _ hψ hlt; exact product_protects (A := A) hκ gch d hψ hlt
  obtain ⟨a,ha,hχ,mt⟩ := tf.menu_tail hp hr he hθ
  have start : ∃ r < ρ, ¬BadCofinal A S ρ → ∀ b, r < b → ∀ s : Bool, ∀ c : PosetRO (ProductOrder d),
      TupleCover (ProductOrder d) PUnit.{u+1} (@entry ρ b s) c := by
    by_cases bad : BadCofinal A S ρ
    · exact ⟨a,ha,fun no => (no bad).elim⟩
    obtain ⟨r,hr',late⟩ := (h.full_graphs hκ).tail_singleton bad
    exact ⟨r,hr',fun _ => late⟩
  obtain ⟨r,hr',late⟩ := start
  let t := max a r
  have ht : t < ρ := max_lt ha hr'
  have hk := hr.isSuccLimit.succ_lt ht
  have hχt : χ ≤ t := hχ.trans (le_max_left _ _)
  have hrt : r < succ t := (le_max_right _ _).trans_lt (lt_succ _)
  have menu : MenuTail (ProductOrder d) ρ χ (succ t) :=
    fun b hb => mt b ((succ_le_succ (le_max_left _ _)).trans hb)
  refine ⟨t,ht,hχt,hk,⟨menu,singleton_pools menu.banks ⊤,?_⟩,fun no s => late no _ hrt s ⊤⟩
  intro c hc
  refine ⟨pool_number (hχt.trans_lt (lt_succ _)) hk menu.banks hc,?_⟩
  intro s
  rw [h.tail_number hκ hr s hc]
  by_cases bad : BadCofinal A S ρ
  · rw [ite_eq_left bad]
    obtain ⟨J,size,cov⟩ := tail_upper (A := A) hκ gch d hr (succ t) s c
    have low := cov.bound hk
    rw [h.tail_number hκ hr s hc,ite_eq_left bad] at low
    exact ⟨J,size.antisymm low,cov⟩
  rw [ite_eq_right bad]
  exact ⟨PUnit.{u+1},mk_punit,late bad _ hrt s c⟩

#print axioms TailFunctions.menu_tail
#print axioms MenuTail.banks
#print axioms MenuTail.joint
#print axioms Mixed.common_cut
end MixedBV
end
