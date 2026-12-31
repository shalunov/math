import JR.Paths

/-! A finite witness to strict improvement by one rotation. -/
open Set
open scoped Classical
namespace JR

variable {X Y : Type*} {R M : Set (X × Y)}

/-- Two occurrences of bad pairs are counted separately, including when
they are the same pair. The last entry of the rotated tuple costs at most one. -/
theorem rotate_two_bad {a e : X} {b d : Y} (h₀ : (a,b) ∈ M \ R) (h₁ : (e,d) ∈ M \ R)
    (h : Route R M a d) :
    ∃ (n : ℕ) (u : Fin (n+2) → X) (v : Fin (n+2) → Y),
      (∀ i, (u i, v i) ∈ M) ∧ (∑ i, cost R (u i) (v i)) = 2 ∧
      (∑ i, cost R (u i) (v (finRotate _ i))) = cost R e b ∧ cost R e b ≤ 1 := by
  obtain ⟨n, x, y, hx, hy, hf, hg⟩ := h.tuple
  let u : Fin (n+2) → X := Fin.snoc x e
  let v : Fin (n+2) → Y := Fin.cons b y
  have hhead : (u 0, v 0) ∈ M \ R := by
    simpa only [u, v, Fin.snoc_apply_zero, Fin.cons_zero, hx] using h₀
  have hlast : (u (Fin.last n).succ, v (Fin.last n).succ) ∈ M \ R := by
    dsimp only [u, v]
    rw [Fin.cons_succ, Fin.succ_last, Fin.snoc_last, hy]
    exact h₁
  have hmid (j : Fin n) : (u j.castSucc.succ, v j.castSucc.succ) ∈ M ∩ R := by
    dsimp only [u, v]
    rw [Fin.cons_succ, Fin.succ_castSucc, Fin.snoc_castSucc]
    exact hg j
  refine ⟨n, u, v, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Fin.cases hhead.1 (fun j => Fin.lastCases hlast.1 (fun k => (hmid k).1) j) i
  · have hz : ∑ j : Fin n, cost R (u j.castSucc.succ) (v j.castSucc.succ) = 0 :=
      Finset.sum_eq_zero fun j _ => ite_eq_left (hmid j).2
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, hz]
    have ha : cost R (u 0) (v 0) = 1 := ite_eq_right hhead.2
    have hb : cost R (u (Fin.last n).succ) (v (Fin.last n).succ) = 1 := ite_eq_right hlast.2
    rw [ha, hb, zero_add, one_add_one_eq_two]
  · have hv : (fun i => v (finRotate _ i)) = (Fin.snoc y b : Fin (n+2) → Y) :=
      (Fin.snoc_eq_cons_rotate y b).symm
    have hz : ∑ i : Fin (n+1), cost R (u i.castSucc) (v (finRotate _ i.castSucc)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [congrFun hv i.castSucc]
      dsimp only [u]
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact ite_eq_left (hf i)
    rw [Fin.sum_univ_castSucc, hz, zero_add, finRotate_last]
    exact congrArg₂ (cost R) (Fin.snoc_last _ _) (Fin.cons_zero _ _)
  · by_cases h : (e,b) ∈ R
    · exact (show cost R e b = 0 from ite_eq_left h).trans_le zero_le_one
    · exact (show cost R e b = 1 from ite_eq_right h).le

theorem cyclic_excludes_route (hc : Cyclic R M) {a e : X} {b d : Y}
    (h₀ : (a,b) ∈ M \ R) (h₁ : (e,d) ∈ M \ R) : ¬ Route R M a d := by
  intro h
  obtain ⟨n,u,v,hm,hs,ht,he⟩ := rotate_two_bad h₀ h₁ h
  have hle := hc (n+2) u v hm (finRotate _)
  rw [hs, ht] at hle
  linarith

theorem cyclic_bipartite (hc : Cyclic R M) : Bipartite R M :=
  fun _ _ _ _ h₀ h₁ h => cyclic_excludes_route hc h₀ h₁ (bipartite_normal h)

theorem cyclic_preorder {S N : Set (X × X)} (hr : ∀ x, (x,x) ∈ S)
    (ht : ∀ ⦃u v w⦄, (u,v) ∈ S → (v,w) ∈ S → (u,w) ∈ S)
    (hc : Cyclic S N) : NoPath S N id id :=
  fun _ _ _ _ h₀ h₁ h => cyclic_excludes_route hc h₀ h₁ (preorder_normal hr ht h)

end JR
