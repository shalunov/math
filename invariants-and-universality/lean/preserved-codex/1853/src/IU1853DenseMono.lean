import IU1853CarrierCompact
import Mathlib.Data.Fintype.Pigeonhole

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- Lemma 3.5. Failure of high density produces a fixed vector
cone above which the complement has matrices of every density.
One root recurs at arbitrarily high levels because its level is finite. -/
theorem complementary_matrices {ι : Type} [Finite ι] {s : ℕ → ℕ}
    (hs : StrictMono s) {Q : Set (ι → BinNode)} (h : ¬ HighlyDense s Q) :
    ∃ k, ∃ r ∈ vectorLevel s k, ∀ n : ℕ,
      ∃ N, OnTree s N ∧ CoversAbove s n r N ∧ BoxIn N Qᶜ := by
  classical
  obtain ⟨k,hk⟩ := not_forall.1 h
  have miss (m : ℕ) : ∃ r : ↥(vectorLevel (ι := ι) s k), ∃ M,
      OnTree s M ∧ Covers s m M ∧
      ¬ ∃ z, InProduct M z ∧ Extends r.val z ∧ z ∈ Q := by
    by_contra hnone
    apply hk
    refine ⟨m,?_⟩
    intro M ht hc r hr
    by_contra hmiss
    exact hnone ⟨⟨r,hr⟩,M,ht,hc,hmiss⟩
  choose r M ht hc hmiss using miss
  let _ : Finite ↥(vectorLevel (ι := ι) s k) := (vectorLevel_finite s k).to_subtype
  obtain ⟨p,hp⟩ := Finite.exists_infinite_fiber r
  refine ⟨k,p.val,p.property,?_⟩
  intro n
  have hex : ∃ m ≥ n, r m = p := by
    by_contra hnone
    apply Set.infinite_coe_iff.1 hp
    apply (finite_lt_nat n).subset
    intro m hm
    exact lt_of_not_ge (fun hge => hnone ⟨m,hge,hm⟩)
  obtain ⟨m,hn,rfl⟩ := hex
  let N (i : ι) := {x ∈ M m i | (r m).val i <+: x}
  have hcov : CoversAbove s m (r m).val N := by
    intro i u hu hru
    obtain ⟨z,hz,huz⟩ := hc m i u hu
    exact ⟨z,⟨hz,hru.trans huz⟩,huz⟩
  refine ⟨N,(ht m).sub (fun _ _ hz => hz.1),hcov.mono hs hn,?_⟩
  exact fun z hz hq => hmiss m ⟨z,fun i => (hz i).1,fun i => (hz i).2,hq⟩

/-- Theorem 3.6 at the root. The color and the vector cone are
fixed independently of the requested density. -/
theorem dense_mono {ι : Type} [Finite ι] [Nonempty ι] (h : OneHD ι)
    {s : ℕ → ℕ} (hs : StrictMono s) (h0 : s 0 = 0) (c : (ι → BinNode) → Bool) :
    ∃ d, ∃ r ∈ vectorLevel s d, ∃ b : Bool, ∀ n ≥ d, DominatingMatrix c r (s n) b := by
  let Q := {z | c z = false}
  by_cases hq : HighlyDense s Q
  · refine ⟨0,fun _ => [],fun _ => h0.symm,false,?_⟩
    intro n _
    obtain ⟨M,_,hc,hb⟩ := hdhl_of_oneHD h hs h0 Q hq (n+1) (Nat.succ_pos n)
    exact ⟨M,fun i u hu _ => hc.mono hs (Nat.le_succ n) i u hu,hb⟩
  · obtain ⟨k,r,hr,hall⟩ := complementary_matrices hs hq
    refine ⟨k,r,hr,true,?_⟩
    intro n _
    obtain ⟨N,_,hc,hb⟩ := hall n
    exact ⟨N,hc,fun z hz => Bool.eq_true_of_not_eq_false (hb z hz)⟩

#print axioms complementary_matrices
#print axioms dense_mono

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
