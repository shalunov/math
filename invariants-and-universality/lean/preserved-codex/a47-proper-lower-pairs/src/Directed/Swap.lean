import Directed.ActiveFactor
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

def τ (a b i : N M) := if i = a then b else if i = b then a else i

theorem tauPC (p : Computes o a) (q : Computes o b) (h : Computes o c) :
    Computes o (fun i => τ (a i) (b i) (c i)) :=
  (Check.eq h p).choose q ((Check.eq h q).choose p h)

theorem tau_a (a b : N M) : τ a b a = b := by simp [τ]

theorem tau_b (a b : N M) : τ a b b = a := by
  by_cases e : b = a <;> simp [τ,e]

theorem tau_symm (a b : N M) : τ a b = τ b a := by
  funext i
  by_cases e : i = a
  · rw [e,tau_a,tau_b]
  by_cases u : i = b
  · rw [u,tau_b,tau_a]
  simp only [τ,ite_eq_right e,ite_eq_right u]

theorem tau_off (p : i ≠ j) (q : i ≠ k) : τ j k i = i := by
  simp only [τ,ite_eq_right p,ite_eq_right q]

theorem tau_sq (a b i : N M) : τ a b (τ a b i) = i := by
  by_cases e : i = a
  · rw [e,tau_a,tau_b]
  by_cases u : i = b
  · rw [u,tau_b,tau_a]
  rw [tau_off e u,tau_off e u]

theorem tau_inj (a b : N M) {i j} (e : τ a b i = τ a b j) : i = j :=
  (tau_sq a b i).symm.trans ((congrArg (τ a b) e).trans (tau_sq a b j))

theorem tau_comm (a b j k i : N M) :
    τ a b (τ j k i) = τ (τ a b j) (τ a b k) (τ a b i) := by
  by_cases e : i = j
  · rw [e,tau_a,tau_a]
  by_cases u : i = k
  · rw [u,tau_b,tau_b]
  rw [tau_off e u,tau_off (fun t => e (tau_inj _ _ t)) (fun t => u (tau_inj _ _ t))]

theorem tau_move (a b j k i : N M) :
    τ a b (τ j k i) = τ j k (τ (τ j k a) (τ j k b) i) := by
  rw [tau_comm j k,tau_sq,tau_sq]

theorem tau_lt (a : i < n) (b : j < n) (c : k < n) : τ i j k < n := by
  unfold τ
  split
  · exact b
  split
  · exact a
  exact c

def send (n j i : N M) := if j = n then i else τ 0 1 (τ n j i)

def undo (n j i : N M) := if j = n then i else τ n j (τ 0 1 i)

theorem send_undo (n j i : N M) : send n j (undo n j i) = i := by
  by_cases e : j = n <;> simp [send,undo,e,tau_sq]

theorem undo_send (n j i : N M) : undo n j (send n j i) = i := by
  by_cases e : j = n <;> simp [send,undo,e,tau_sq]

theorem send_j (a : 1 < n) (j : N M) : send n j j = n := by
  by_cases h : j = n
  · rw [send,ite_eq_left h,h]
  rw [send,ite_eq_right h,tau_b]
  exact tau_off (Ne.symm (ne_of_lt (llt (zle _) a))) (Ne.symm (ne_of_lt a))

theorem send_off (a : 1 < n) (p : j ≤ n) (h : n < i) : send n j i = i := by
  have l := tll a (.inr h)
  unfold send
  split
  · rfl
  rw [tau_off (Ne.symm (ne_of_lt h)) (Ne.symm (ne_of_lt (llt p h)))]
  exact tau_off (Ne.symm (ne_of_lt (llt (zle _) l))) (Ne.symm (ne_of_lt l))

end Alt
end Letter

end Product

end Directed
