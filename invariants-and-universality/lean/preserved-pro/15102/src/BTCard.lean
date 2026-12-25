import WLowerABase

/-! Bound the cardinal of an algebra by counting all finite expressions,
including arbitrary scalar coefficients from the given field. -/
namespace Blocks
open Cardinal
universe u
variable {k G J : Type u} [Field k] [AddCommGroup G] [Module k G]

namespace Table

def step (m : G →ₗ[k] G →ₗ[k] G) (S : Set G) : Set G :=
  S ∪ Set.range (fun xy : S × S => xy.1.val + xy.2.val) ∪
    Set.range (fun rx : k × S => rx.1 • rx.2.val) ∪
    Set.range (fun xy : S × S => m xy.1.val xy.2.val)

theorem union_card {G : Type u} {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) {S R : Set G} (hs : #S ≤ a)
    (hr : #R ≤ a) : #(S ∪ R : Set G) ≤ a :=
  (mk_union_le _ _).trans ((add_le_add hs hr).trans_eq (add_eq_self ha))

theorem pair_card {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) {X Y : Type u}
    (hx : #X ≤ a) (hy : #Y ≤ a) : #(X × Y) ≤ a := by
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' hx hy).trans_eq (mul_eq_self ha)

theorem step_card (m : G →ₗ[k] G →ₗ[k] G) {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hk : #k ≤ a) {S : Set G} (hs : #S ≤ a) : #(step m S) ≤ a := by
  have h := pair_card ha hs hs
  exact union_card ha (union_card ha (union_card ha hs (mk_range_le.trans h))
    (mk_range_le.trans (pair_card ha hk hs))) (mk_range_le.trans h)

def stages (m : G →ₗ[k] G →ₗ[k] G) (g : J → G) : ℕ → Set G
  | 0 => {0} ∪ Set.range g
  | n+1 => step m (stages m g n)

theorem stages_mono (m : G →ₗ[k] G →ₗ[k] G) (g : J → G) :
    Monotone (stages m g) :=
  monotone_nat_of_le_succ fun _ _ hx => Or.inl (Or.inl (Or.inl hx))

theorem covered {m : G →ₗ[k] G →ₗ[k] G} {g : J → G} (gen : Width.AlgGenerates m g) :
    ⋃ n, stages m g n = Set.univ := by
  have mono := stages_mono m g
  apply Set.eq_univ_of_forall
  refine gen (fun x => x ∈ ⋃ n, stages m g n)
    (Set.mem_iUnion.mpr ⟨0,Or.inl rfl⟩)
    (fun j => Set.mem_iUnion.mpr ⟨0,Or.inr (Set.mem_range_self j)⟩)
    (fun x y hx hy => ?_) (fun r x hx => ?_) (fun x y hx hy => ?_)
  · obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hx
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨max s t + 1,?_⟩
    rw [stages, step]
    exact Or.inl (Or.inl (Or.inr ⟨(⟨x, mono (le_max_left s t) hs⟩,
       ⟨y, mono (le_max_right s t) ht⟩),rfl⟩))
  · obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨s+1, Or.inl (Or.inr ⟨(r,⟨x,hs⟩),rfl⟩)⟩
  · obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hx
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨max s t + 1,?_⟩
    rw [stages, step]
    exact Or.inr ⟨(⟨x, mono (le_max_left s t) hs⟩,
       ⟨y, mono (le_max_right s t) ht⟩),rfl⟩

end Table

theorem gen_card {m : G →ₗ[k] G →ₗ[k] G} {g : J → G}
    (gen : Width.AlgGenerates m g) {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hk : #k ≤ a) (hj : #J ≤ a) : #G ≤ a := by
  have hs (n : ℕ) : #(Table.stages m g n) ≤ a := by
    induction n with
    | zero =>
      rw [Table.stages]
      exact Table.union_card ha (by rw [mk_singleton]; exact one_lt_aleph0.le.trans ha)
        (mk_range_le.trans hj)
    | succ n ih => exact Table.step_card m ha hk ih
  have h := mk_iUnion_le_lift (Table.stages m g)
  simp only [Table.covered gen, mk_univ, mk_nat, lift_aleph0, lift_uzero] at h
  exact h.trans ((mul_le_mul' ha (ciSup_le' hs)).trans_eq (mul_eq_self ha))

end Blocks
