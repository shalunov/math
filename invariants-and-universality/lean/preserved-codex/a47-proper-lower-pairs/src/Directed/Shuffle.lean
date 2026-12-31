import Directed.Action
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

namespace Letter
open PrimeRow
variable {u₀ p₀ q₀ h₀ a₀ b₀ c₀ d₀ : N M}

namespace Alt
variable {x₁ x₂ y₁ y₂ z₁ z₂ i₁ i₂ : N M}

def Shuffle (n j a b : N M) :=
  ∃ k, k ≤ n ∧ ∃ u v, u < n ∧ v < n ∧ u ≠ v ∧
    ∀ i, send n j (τ a b i) = τ u v (send n k i)

theorem shuffle_flip (h : Shuffle n j a₀ b₀) : Shuffle n j b₀ a₀ := by
  unfold Shuffle at h ⊢
  rwa [tau_symm b₀ a₀]

theorem shuffle_top (v : 1 < n) (u : b₀ < n) : Shuffle n n n b₀ := by
  refine ⟨b₀,.inr u,0,1,llt (zle _) v,v,ne_of_lt (next _),?_⟩
  intro i
  simp only [send,ite_true,ite_eq_right (ne_of_lt u),tau_sq]

theorem shuffle_at (v : 1 < n) (u : j < n) (w : b₀ ≤ n) (e : j ≠ b₀) :
    Shuffle n j j b₀ := by
  rcases w with rfl|l
  · refine ⟨_,refl _,0,1,llt (zle _) v,v,ne_of_lt (next _),?_⟩
    intro i
    rw [tau_symm j,send,ite_eq_right (ne_of_lt u),tau_sq,send,ite_eq_left rfl]
  have z := llt (zle _) v
  refine ⟨b₀,.inr l,τ 0 1 j,τ 0 1 b₀,tau_lt z v u,tau_lt z v l,
    fun d => e (tau_inj _ _ d),?_⟩
  intro i
  rw [send,ite_eq_right (ne_of_lt u),send,ite_eq_right (ne_of_lt l),
    tau_move n j j b₀, tau_off (Ne.symm (ne_of_lt u)) (Ne.symm (ne_of_lt l)),tau_a,
    tau_comm 0 1 j b₀]

theorem shuffle_out (v : 1 < n) (u : j < n) (p : a₀ ≤ n) (q : b₀ ≤ n)
    (e : a₀ ≠ b₀) (s : a₀ ≠ j) (t : b₀ ≠ j) : Shuffle n j a₀ b₀ := by
  have low {i} (l : i ≤ n) (h : i ≠ j) : τ n j i < n := by
    rcases l with rfl|x
    · rw [tau_a];exact u
    rw [tau_off (ne_of_lt x) h];exact x
  have z := llt (zle _) v
  refine ⟨j,.inr u,τ 0 1 (τ n j a₀),τ 0 1 (τ n j b₀),
    tau_lt z v (low p s),tau_lt z v (low q t),
    fun d => e (tau_inj _ _ (tau_inj _ _ d)),?_⟩
  intro i
  rw [send,ite_eq_right (ne_of_lt u),send,ite_eq_right (ne_of_lt u),
    tau_comm n j,tau_comm 0 1]

theorem shuffle (v : 1 < n) (u : j ≤ n) (p : a₀ ≤ n) (q : b₀ ≤ n)
    (e : a₀ ≠ b₀) : Shuffle n j a₀ b₀ := by
  rcases u with rfl|u
  · rcases p with rfl|p
    · exact shuffle_top v (q.resolve_left (Ne.symm e))
    rcases q with rfl|q
    · exact shuffle_flip (shuffle_top v p)
    exact ⟨_,refl _,a₀,b₀,p,q,e,fun _ => by simp [send]⟩
  by_cases a : a₀ = j
  · subst a₀;exact shuffle_at v u q e
  by_cases b : b₀ = j
  · subst b₀;exact shuffle_flip (shuffle_at v u p (Ne.symm e))
  exact shuffle_out v u p q e a b

end Alt
end Letter

end Product

end Directed
