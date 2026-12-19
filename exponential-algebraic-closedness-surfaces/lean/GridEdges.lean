module
public import GridLines
@[expose] public section
noncomputable section
open Set Polynomial
namespace EAC.ResultI.Count.Grid

variable {L : ℤ} {d e : ℕ} {f : ℤ → ℤ → ℝ}

theorem edges (hL : 0 < L) (ha : Axis d e f) {x y : ℤ} (hxy : f x y ≠ 0)
    (u v : Z2 → ℤ) (huv : Function.Injective (fun z => (u z,v z))) (b : ℤ)
    (J : Finset ℤ) (S : Finset Z2) (hs : ∀ z ∈ S, u z ∈ J ∧ v z ∈ J)
    (hbad : ∀ z ∈ S, mixed L (u z) (fun i => f i ((v z+b)*L))) :
    S.card ≤ e*J.card + 3*d*J.card := by
  classical
  let g := fun z => f x ((v z+b)*L)
  apply split (P := fun z => g z = 0) (Q := fun z => g z ≠ 0) (fun z _ => eq_or_ne _ _)
  · intro U hU hu
    obtain ⟨p,hp,he⟩ := ha.2 x
    have hn : p ≠ 0 := fun h => hxy (by rw [← he,h,eval_zero])
    apply fibers (fun z hz => (hs z (hU hz)).1)
    intro w T ht hw
    refine (inject_count (T := p.roots.toFinset) (fun z => (↑((v z+b)*L) : ℝ)) ?_ ?_).trans
      (p.roots.toFinset_card_le.trans (p.card_roots'.trans hp))
    · intro z hz
      exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ((he _).trans (hu z (ht hz))))
    · intro z hz w' hw' h
      exact huv (Prod.ext ((hw z hz).trans (hw w' hw').symm)
        (add_right_cancel (mul_right_cancel₀ hL.ne' (Int.cast_injective h))))
  · intro U hU hu
    apply fibers (fun z hz => (hs z (hU hz)).2)
    intro w T ht hw
    rcases T.eq_empty_or_nonempty with he|⟨z,hz⟩
    · simp [he]
    have hn := hu z (ht hz)
    unfold g at hn
    rw [hw z hz] at hn
    have hi : InjOn u (↑T) := fun i h j k e => huv (Prod.ext e ((hw i h).trans (hw j k).symm))
    rw [← Finset.card_image_iff.mpr hi]
    apply line_count hL (ha.1 _) hn
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have h := hbad j (hU (ht hj))
    rwa [hw j hj] at h

def diff (f : ℤ → ℤ → ℝ) (x y : ℤ) := f x (y+1) - f x y

theorem descend (ha : Axis d (e+1) f) : Axis d e (diff f) := by
  constructor
  · intro y
    obtain ⟨p,hp,he⟩ := ha.1 (y+1)
    obtain ⟨q,hq,hf⟩ := ha.1 y
    exact ⟨p-q,(natDegree_sub_le ..).trans (max_le hp hq),
      fun i => by rw [eval_sub,he,hf]; rfl⟩
  · intro x
    obtain ⟨p,hp,he⟩ := ha.2 x
    refine ⟨taylor 1 p - p,?_,fun j => ?_⟩
    · by_cases hn : taylor 1 p - p = 0
      · simp [hn]
      have h' : p ≠ 0 := by intro h; simp [h] at hn
      apply Nat.le_of_lt_succ
      rw [natDegree_lt_iff_degree_lt hn]
      exact (degree_sub_lt_right (degree_taylor p 1) h' (leadingCoeff_taylor _ _)).trans_le
        (degree_le_natDegree.trans (by exact_mod_cast hp))
    · rw [eval_sub,taylor_eval,← Int.cast_one (R := ℝ),← Int.cast_add,he,he]
      rfl

theorem bottom (ha : Axis d 0 f) : ∀ x y, diff f x y = 0 := by
  intro x y
  obtain ⟨p,hp,he⟩ := ha.2 x
  rw [diff,← he,← he,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp),eval_C,eval_C,sub_self]

end EAC.ResultI.Count.Grid
end
