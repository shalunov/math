module
public import IU156SplitCore
public import IU156Subalgebra

/-! Corollary 15.6.3. Project the generating family to the complement
and take its span. In the translation module take the span of the orbit
of the projected family under this entire complement. -/
@[expose] public section
open scoped Cardinal
open Multiplicative
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Split
noncomputable section
variable {K : Type} [Field K] {M V : Type u} [AddCommGroup M] [AddCommGroup V]
  [Module K M] [Module K V]
variable (φ : Multiplicative V →* MulAut (Multiplicative M))
variable {X : Type u} {c : Cardinal.{u}}

private theorem span_bound {A : Type u} [AddCommGroup A] [Module K A]
    (hc : ℵ₀ ≤ c) (hK : Cardinal.lift.{u} (Cardinal.mk K) ≤ c)
    {S : Set A} (hS : Cardinal.mk S ≤ c) : Cardinal.mk (Submodule.span K S) ≤ c := by
  obtain ⟨D,hD,_,hs,hd⟩ := generated_add_card (· + ·) (fun k : ULift.{u} K => (k.down • ·))
    hc (show Cardinal.mk (ULift.{u} K) ≤ c from hK) hS
  let T : Submodule K A := { D.toAddSubmonoid with smul_mem' := fun k {x} hx => hs ⟨k⟩ x hx }
  have hsub : Submodule.span K S ≤ T := Submodule.span_le.mpr hD
  exact (Cardinal.mk_le_of_injective (Submodule.inclusion_injective hsub)).trans hd

theorem product_bound {A B : Type u} (hc : ℵ₀ ≤ c)
    (ha : Cardinal.mk A ≤ c) (hb : Cardinal.mk B ≤ c) : Cardinal.mk (A × B) ≤ c := by
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' ha hb).trans_eq (Cardinal.mul_eq_self hc)

theorem seed_bound (hc : ℵ₀ ≤ c) (hM : Cardinal.mk M ≤ c) (hV : Cardinal.mk V ≤ c) :
    Cardinal.mk (Seed φ) ≤ c := by
  apply (Cardinal.mk_congr SemidirectProduct.equivProd).le.trans
  exact product_bound hc hM hV

theorem restrict (hc : ℵ₀ ≤ c) (hK : Cardinal.lift.{u} (Cardinal.mk K) ≤ c)
    (hlin : ∀ (v : V) (r : K) (m : M),
      (φ (ofAdd v) (ofAdd (r • m))).toAdd = r • (φ (ofAdd v) (ofAdd m)).toAdd)
    (S : Set (X → Seed φ)) (hS : Cardinal.mk S ≤ c) :
    ∃ (T : Submodule K (X → M)) (U : Submodule K (X → V))
      (hi : ∀ v ∈ U, ∀ m ∈ T, act φ v m ∈ T), Cardinal.mk (Restricted φ T U hi) ≤ c ∧
      ∀ x ∈ S, ∃ a, embed φ T U hi a = x := by
  let lin (x : S) (i : X) := (x.val i).right.toAdd
  let tr (x : S) (i : X) := (x.val i).left.toAdd
  let U := Submodule.span K (Set.range lin)
  let orbit (p : U × S) := act φ p.1.val (tr p.2)
  let T := Submodule.span K (Set.range orbit)
  have hU : Cardinal.mk U ≤ c := span_bound hc hK (Cardinal.mk_range_le.trans hS)
  have hT : Cardinal.mk T ≤ c :=
    span_bound hc hK (Cardinal.mk_range_le.trans (product_bound hc hU hS))
  have hi (v) (hv : v ∈ U) (m) (hm : m ∈ T) : act φ v m ∈ T := by
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨⟨w,x⟩,rfl⟩ := hm
      change act φ v (act φ w.val (tr x)) ∈ T
      rw [← act_add]
      exact Submodule.subset_span (Set.mem_range_self (f := orbit)
        (⟨v + w.val,U.add_mem hv w.property⟩,x))
    | zero =>
      have hz : act φ v 0 = 0 := by ext i; simp [act]
      rw [hz]
      exact T.zero_mem
    | add x y _ _ hx hy =>
      rw [act_sum]
      exact T.add_mem hx hy
    | smul r x _ hx =>
      have hs : act φ v (r • x) = r • act φ v x := funext fun i => hlin (v i) r (x i)
      rw [hs]
      exact T.smul_mem r hx
  refine ⟨T,U,hi,seed_bound _ hc hT hU,?_⟩
  intro x hx
  let p : S := ⟨x,hx⟩
  have hl : lin p ∈ U := Submodule.subset_span ⟨p,rfl⟩
  have ht : tr p ∈ T := Submodule.subset_span ⟨(0,p),act_zero φ (tr p)⟩
  exact ⟨⟨ofAdd ⟨tr p,ht⟩,ofAdd ⟨lin p,hl⟩⟩,rfl⟩

#print axioms seed_bound
#print axioms restrict
end
end IU.Root.Ch17.JointGroups.Boundary.Split
