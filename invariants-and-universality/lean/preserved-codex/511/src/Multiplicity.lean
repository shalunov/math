import Rebase

/-! Independent-Classes.tex, ind:thm:class, lines 104–107. -/

namespace IU.Ch5

/-- Finite approximations to an infinite multiplicity demand. For each
finite list of unary tests on the quotient and each finite size, there
are that many distinct classes with the requested answers. -/
def Many {M I : Type} (T : Theory M I) (i : I) : Prop :=
  ∃ c : M, T.tag c = some i ∧
    ∀ (s : Finset (↥(T.D Unit))) (m : ℕ), ∃ w : ℕ → M,
      (∀ n < m, ∀ q ∈ s,
        (∀ x y : M, T.E x y → (q.val (fun _ => x) ↔ q.val (fun _ => y))) →
        (q.val (fun _ => w n) ↔ q.val (fun _ => c))) ∧
      ∀ n < m, ∀ k < m, T.E (w n) (w k) → n = k

/-- Countable realization promotes all the finite approximations to one
sequence. The fingerprints use every invariant formula, so no isolating
formula for the class type is needed. -/
theorem many_iff {M I : Type} {T : Theory M I} (rich : Rich T) (i : I) :
    Many T i ↔ ∃ w : ℕ → M, (∀ n, T.tag (w n) = some i) ∧
      ∀ n m, T.E (w n) (w m) → n = m := by
  classical
  constructor
  · rintro ⟨c, hc, h⟩
    have := (T.count Unit).to_subtype
    let K := (↥(T.D Unit)) × ℕ × ℕ
    let inv (q : ↥(T.D Unit)) :=
      ∀ x y : M, T.E x y → (q.val (fun _ => x) ↔ q.val (fun _ => y))
    let unary (q : ↥(T.D Unit)) (z : Option Bool → M) :=
      inv q → (q.val (fun _ => z (some false)) ↔ q.val (fun _ => c))
    let diff (n m : ℕ) (z : Option Bool → M) :=
      T.E (z (some false)) (z (some true)) → n = m
    have hTrue : (fun _ : Option Bool → M => True) ∈ T.D (Option Bool) := by
      simpa using T.eq (α := Option Bool) none none
    have hu (q : ↥(T.D Unit)) : unary q ∈ T.D (Option Bool) := by
      by_cases hi : inv q
      · have hq := T.pull q.property (fun _ => some false)
        by_cases ht : q.val (fun _ => c)
        · simpa only [unary, hi, ht, true_implies, iff_true, Function.comp_def] using hq
        · simpa only [unary, hi, ht, true_implies, iff_false, Function.comp_def] using T.neg hq
      · simpa only [unary, hi, false_implies] using hTrue
    have hd (n m : ℕ) : diff n m ∈ T.D (Option Bool) := by
      by_cases he : n = m
      · simpa only [diff, he, implies_true] using hTrue
      · simpa only [diff, he, imp_false] using
          T.neg (T.defined (some false) (some true))
    let v (k : K) (b : Bool) : ℕ := if b then k.2.2 else k.2.1
    let P (k : K) (z : Option Bool → M) := unary k.1 z ∧ diff k.2.1 k.2.2 z
    have fs (s : Finset K) : ∃ x : ℕ → M, ∀ k ∈ s, P k (plug c (x ∘ v k)) := by
      let bound (k : ↥s) := max k.val.2.1 k.val.2.2
      obtain ⟨b, hb⟩ := (Set.finite_range bound).bddAbove
      obtain ⟨x, hx, he⟩ := h (s.image Prod.fst) (b + 1)
      refine ⟨x, fun k hk => ?_⟩
      have hmax : max k.2.1 k.2.2 ≤ b := hb (Set.mem_range_self (f := bound) ⟨k, hk⟩)
      have hn := Nat.lt_succ_of_le (max_le_iff.mp hmax).1
      have hm := Nat.lt_succ_of_le (max_le_iff.mp hmax).2
      exact ⟨hx k.2.1 hn k.1 (Finset.mem_image_of_mem _ hk), he k.2.1 hn k.2.2 hm⟩
    obtain ⟨w, hw⟩ := rich c K (fun _ => Bool) P v
      (fun k => T.conj (hu k.1) (hd k.2.1 k.2.2)) fs
    refine ⟨w, fun n => Eq.trans (T.complete ?_) hc, fun n m =>
      (hw (⟨_, T.eq () ()⟩, n, m)).2⟩
    intro Q hQ
    exact (hw (⟨Q, hQ⟩, n, n)).1
  · rintro ⟨w, ht, hd⟩
    exact ⟨w 0, ht 0, fun _ _ => ⟨w,
      fun n _ q _ => T.same (ht n) (ht 0) _ q.property, fun n _ m _ => hd n m⟩⟩

end IU.Ch5

#print axioms IU.Ch5.many_iff
