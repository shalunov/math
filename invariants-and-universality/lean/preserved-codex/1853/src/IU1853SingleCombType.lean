import IU1853SparseEmbedding
import IU1853CombPullback
import IU1853StrongCombExtension

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation

/-- Level-synchronized complete binary embeddings. The first level can
be any level, and gaps between successive levels need not be constant. -/
def StrongBinary (φ : BinNode → BinNode) : Prop :=
  Injective φ ∧ PreservesDirections φ ∧
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ x, (φ x).length = l x.length

def standardTooth (n : ℕ) : BinNode := List.replicate (2*n) false ++ [true]

theorem StrongBinary.comp {φ ψ : BinNode → BinNode} (hp : StrongBinary φ)
    (hq : StrongBinary ψ) : StrongBinary (φ ∘ ψ) := by
  obtain ⟨hi,hd,l,hl,hφ⟩ := hp
  obtain ⟨hj,he,k,hk,hψ⟩ := hq
  exact ⟨hi.comp hj,fun s t b h => hd _ _ b (he s t b h),l ∘ k,hl.comp hk,
    fun x => (hφ _).trans (congrArg l (hψ x))⟩

/-- The selected levels alternate between spine and tooth. At a tooth
level the continuing spine must pass on the left, so the entire comb
extends to an image of the fixed comb under a strong embedding. -/
theorem extend_comb_passing_left {s t : ℕ → BinNode}
    (hs : IsBinaryChain false s)
    (ht : ∀ n, s n ++ [true] <+: t n ∧ (t n).length < (s (n+1)).length)
    (hp : ∀ n, (s (n+1)).take (t n).length ++ [false] <+: s (n+1)) :
    ∃ ψ, StrongBinary ψ ∧ ∀ n, ψ (standardTooth n) = t n := by
  let a (n : ℕ) := (s (n+1)).take (t n).length
  have ha (n : ℕ) : (a n).length = (t n).length :=
    (List.length_take ..).trans (min_eq_left (ht n).2.le)
  let S (i : ℕ) := if i % 2 = 0 then s (i/2) else a (i/2)
  have sev (n : ℕ) : S (2*n) = s n := by simp [S]
  have sod (n : ℕ) : S (2*n+1) = a n := by
    unfold S
    rw [ite_eq_right (by omega),show (2*n+1)/2 = n by omega]
  have par (i : ℕ) : ∃ n, i = 2*n ∨ i = 2*n+1 := ⟨i/2,by omega⟩
  have hS : IsBinaryChain false S := by
    intro i
    obtain ⟨n,rfl|rfl⟩ := par i
    · rw [sev,sod]
      refine List.prefix_of_prefix_length_le (hs n) (List.take_prefix _ _) ?_
      rw [List.length_take,min_eq_left (ht n).2.le]
      simpa using (ht n).1.length_le
    · rw [sod,show 2*n+1+1 = 2*(n+1) by omega,sev]
      exact hp n
  have hL : StrictMono (fun n => (S n).length) := by
    apply strictMono_nat_of_lt_succ
    intro i
    simpa using (hS i).length_le
  let B (i : ℕ) := S i ++ [true] ++ List.replicate ((S (i+1)).length - ((S i).length+1)) false
  let T (i : ℕ) := if i % 2 = 0 then t (i/2) else B i
  have tev (n : ℕ) : T (2*n) = t n := by simp [T]
  have hT (i : ℕ) : S i ++ [true] <+: T i ∧ (T i).length = (S (i+1)).length := by
    obtain ⟨n,rfl|rfl⟩ := par i
    · rw [tev,sev,sod,ha]
      exact ⟨(ht n).1,rfl⟩
    · have hB : T (2*n+1) = B (2*n+1) := by
        unfold T
        exact ite_eq_right (by omega)
      rw [hB]
      refine ⟨List.prefix_append _ _,?_⟩
      unfold B
      simp only [List.length_append,List.length_replicate,List.length_singleton]
      exact Nat.add_sub_of_le (hL (Nat.lt_succ_self (2*n+1)))
  obtain ⟨ψ,hi,hd,hl,hψ⟩ := strong_comb_extension S T hS (fun i => (hT i).1)
    (fun i => (hT i).2)
  exact ⟨ψ,⟨hi,hd,_,hL,hl⟩,fun n => (hψ (2*n)).trans (tev n)⟩

/-- Avilés–Todorcevic, Theorem 4, second thinning. Every comb of
the resulting complete subtree, specified solely by its teeth, has
the same strong embedding type in the given strong subtree. -/
theorem complete_subtree_one_comb_type {φ : BinNode → BinNode} (hφ : StrongBinary φ) :
    ∃ θ : BinNode → BinNode, Injective θ ∧ PreservesDirections θ ∧ range θ ⊆ range φ ∧
      ∀ t : ℕ → BinNode, IsZeroOneComb t → range t ⊆ range θ →
        ∃ ψ, StrongBinary ψ ∧ ∀ n, φ (ψ (standardTooth n)) = t n := by
  obtain ⟨hi,hd,l,hl,hlev⟩ := hφ
  obtain ⟨σ,hj,he,_,hpass⟩ := exists_sparse_embedding
  refine ⟨φ ∘ σ,hi.comp hj,fun x y b h => hd _ _ b (he x y b h),?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact mem_range_self _
  intro t ht hsub
  choose x hx using fun n => hsub (mem_range_self n)
  let u := σ ∘ x
  have hu : φ ∘ u = t := funext hx
  have hlt (a b : BinNode) (h : (φ a).length < (φ b).length) : a.length < b.length := by
    rw [hlev,hlev] at h
    exact hl.lt_iff_lt.1 h
  have hcomb : IsZeroOneComb u := strong_comb_pullback hd hlt (hu.symm ▸ ht)
  obtain ⟨s,hs,hst⟩ := hcomb
  have hsp (n : ℕ) : s n ∈ range σ := by
    obtain ⟨q,hq,_⟩ := fork_pullback he (x:=x (n+1)) (y:=x n)
      ((hs n).trans ((List.prefix_append _ _).trans (hst (n+1)).1)) (hst n).1
    exact ⟨q,hq⟩
  have hp (n : ℕ) : (s (n+1)).take (u n).length ++ [false] <+: s (n+1) := by
    have hn : ¬ (u n <+: s (n+1)) := by
      intro h
      exact Bool.false_ne_true (equal_digit_of_common_extension (hs n) ((hst n).1.trans h))
    have hlen := (hst n).2
    obtain ⟨q,hq⟩ := hsp (n+1)
    rw [← hq] at hn hlen ⊢
    exact hpass (x n) q hlen hn
  obtain ⟨ψ,hψ,hr⟩ := extend_comb_passing_left hs hst hp
  exact ⟨ψ,hψ,fun n => (congrArg φ (hr n)).trans (hx n)⟩

#print axioms StrongBinary.comp
#print axioms extend_comb_passing_left
#print axioms complete_subtree_one_comb_type

end InvariantsUniversality.Return.CountableSeparation
