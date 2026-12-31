import Directed.Shuffle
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

def SwapStep (n : N M) := ∀ x a b, x < order n → a < n → b < n → a ≠ b →
  ∃ y, y < order n ∧ ∀ i, act n x (τ a b i) = τ 0 1 (act n y i)

theorem tauD {r : Γ → N M} (a : Num A p) (b : Num A q) (c : Num A r) :
    Num A (fun z => τ (p z) (q z) (r z)) :=
  Num.cond (c.eq a) b (Num.cond (c.eq b) a c)

theorem swapStepD : LocalPred M SwapStep := by
  intro Γ A f n
  let x := Num.norm (V.last A)
  let a := Num.norm (V.last A.up)
  let b := Num.norm (V.last A.up.up)
  let y := Num.norm (V.last A.up.up.up)
  let i := Num.norm (V.last A.up.up.up.up)
  apply D.allN;apply D.allN;apply D.allN
  apply D.imp (x.up.up.lt (orderD n.up.up.up))
  apply D.imp (a.up.lt n.up.up.up)
  apply D.imp (b.lt n.up.up.up)
  apply D.imp (a.up.eq b).neg
  apply D.exN
  apply D.and (y.lt (orderD n.up.up.up.up))
  apply D.allN
  let v := n.up.up.up.up.up
  exact (actD v x.up.up.up.up (tauD a.up.up.up b.up.up i)).eq
    (tauD (Num.const 0) (Num.const 1) (actD v y.up i))

theorem swap_two (p : i < S 1) (q : j < S 1) (h : i ≠ j) : τ i j = τ 0 1 := by
  have l (k : N M) (v : k < S 1) : k = 1 ∨ k = 0 :=
    (ltS.mp v).imp_right fun t => anti (ltS.mp t) (zle _)
  rcases l i p with rfl|rfl <;> rcases l j q with rfl|rfl
  · exact (h rfl).elim
  · exact tau_symm _ _
  · rfl
  exact (h rfl).elim

theorem swap_step (h : 1 < n) : SwapStep n := by
  apply levels swapStepD _ _ h
  · intro x a b l p q e
    refine ⟨x,l,?_⟩
    intro i
    rw [act_two,act_two,swap_two p q e]
  intro m v ih x a b l p q e
  obtain ⟨s,u⟩ := smaller v l
  obtain ⟨k,w,r,t,d,f,g,y⟩ := shuffle v s (ltS.mp p) (ltS.mp q) e
  obtain ⟨j,z,c⟩ := ih _ _ _ u d f g
  refine ⟨_,extends_letter v z w,?_⟩
  intro i
  rw [act_step v,y,c,act_pack v z]

theorem pair_step (h : 1 < n) (l : i < order n)
    (p : j < n) (q : k < n) (e : j ≠ k) (a : a₀ < n) (b : b₀ < n) (d : a₀ ≠ b₀) :
    ∃ y, y < order n ∧ ∀ m, act n i (τ j k (τ a₀ b₀ m)) = act n y m := by
  obtain ⟨x,u,f⟩ := swap_step h _ _ _ l p q e
  obtain ⟨y,w,g⟩ := swap_step h _ _ _ u a b d
  exact ⟨y,w,fun m => by rw [f,g,tau_sq]⟩

end Alt
end Letter

end Product

end Directed
