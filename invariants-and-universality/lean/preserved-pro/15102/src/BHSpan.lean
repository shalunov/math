import BHQuotient
import BTCard
import WAAdapters

/-! Size of the local word basis. This counts words on generator labels,
independently of the cardinality of the scalar field. -/
namespace Blocks
open Cardinal
universe u
variable {k A J : Type u} [Field k] [AddCommGroup A] [Module k A]
  {m : A →ₗ[k] A →ₗ[k] A} {lie : Bool} {n : ℕ} {g : J → A}

def wordSet (m : A →ₗ[k] A →ₗ[k] A) (g : J → A) (n : ℕ) : Set A :=
  {x | ∃ (r : ℕ), r ≤ n ∧ ∃ (v : Fin (r+1) → J), word m r (g ∘ v) = x}

theorem wordSet_right (nil : ∀ v, word m (n+1) v = 0) (j : J) :
    ∀ x ∈ Submodule.span k (wordSet m g n),
      m x (g j) ∈ Submodule.span k (wordSet m g n) := by
  let S := Submodule.span k (wordSet m g n)
  intro x hx
  refine Submodule.span_induction (p := fun z _ => m z (g j) ∈ S)
    ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨r,hr,v,rfl⟩
    rw [← word_snoc]
    rcases hr.eq_or_lt with rfl | lt
    · rw [nil]
      exact S.zero_mem
    · refine Submodule.subset_span ⟨r+1,lt,Fin.snoc v j,?_⟩
      have eq : g ∘ Fin.snoc v j = Fin.snoc (g ∘ v) (g j) := by
        funext i
        cases i using Fin.lastCases <;> simp
      rw [eq]
  · intro a b _ _ ha hb
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem ha hb
  · intro r a _ ha
    rw [map_smul, LinearMap.smul_apply]
    exact S.smul_mem r ha

/-- Reduction to left-normed words uses the Lie derivation identity or associativity. -/
theorem wordSet_span (law : Width.Law lie m) (nil : ∀ v, word m (n+1) v = 0)
    (gen : Width.AlgGenerates m g) :
    Submodule.span k (wordSet m g n) = ⊤ := by
  let S := Submodule.span k (wordSet m g n)
  have stable : ∀ y, ∀ x ∈ S, m x y ∈ S := by
    refine gen (fun y => ∀ x ∈ S, m x y ∈ S) (by simp)
      (wordSet_right nil) ?_ ?_ ?_
    · intro y z hy hz x hx
      rw [map_add]
      exact S.add_mem (hy x hx) (hz x hx)
    · intro a y hy x hx
      rw [map_smul]
      exact S.smul_mem a (hy x hx)
    · intro y z hy hz x hx
      have first := hz _ (hy x hx)
      unfold Width.Law at law
      split at law
      · rw [(Width.jacobi_iff_leibniz m law.1 x y z).mp (law.2 x y z)]
        have skew : m y (m x z) = -m (m x z) y := by
          have h := law.1 (m x z + y)
          simp only [map_add, LinearMap.add_apply, law.1, zero_add, add_zero] at h
          exact eq_neg_of_add_eq_zero_left h
        rw [skew]
        exact S.add_mem first (S.neg_mem (hy _ (hz x hx)))
      · rw [← law]
        exact first
  exact top_unique (fun x _ => gen (fun z => z ∈ S) S.zero_mem
    (fun j => Submodule.subset_span ⟨0,Nat.zero_le n,fun _ => j,rfl⟩)
    (fun _ _ => S.add_mem) (fun r _ => S.smul_mem r)
    (fun x y hx _ => stable y x hx) x)

theorem wordSet_card (m : A →ₗ[k] A →ₗ[k] A) (g : J → A) (n : ℕ)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hj : #J ≤ μ) : #(wordSet m g n) ≤ μ := by
  induction n with
  | zero =>
    refine (mk_le_mk_of_subset (t := Set.range g) ?_).trans (mk_range_le.trans hj)
    rintro _ ⟨r,hr,v,rfl⟩
    obtain rfl := Nat.eq_zero_of_le_zero hr
    exact Set.mem_range_self (v 0)
  | succ n ih =>
    let f := fun p : wordSet m g n × J => m p.1.val (g p.2)
    have bound : #(Set.range g ∪ Set.range f : Set A) ≤ μ :=
      Table.union_card hμ (mk_range_le.trans hj)
        (mk_range_le.trans (Table.pair_card hμ ih hj))
    refine (mk_le_mk_of_subset ?_).trans bound
    rintro _ ⟨r,hr,v,rfl⟩
    cases r with
    | zero => exact Or.inl (Set.mem_range_self (v 0))
    | succ r =>
      exact Or.inr ⟨(⟨word m r (g ∘ Fin.init v),
        r,Nat.le_of_succ_le_succ hr,Fin.init v,rfl⟩,v (Fin.last _)),rfl⟩

theorem local_rank (law : Width.Law lie m) (nil : ∀ v, word m (n+1) v = 0)
    (gen : Width.AlgGenerates m g) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hj : #J ≤ μ) :
    Module.rank k A ≤ μ := by
  rw [← rank_top k A, ← wordSet_span law nil gen]
  exact (rank_span_le _).trans (wordSet_card m g n hμ hj)

end Blocks
