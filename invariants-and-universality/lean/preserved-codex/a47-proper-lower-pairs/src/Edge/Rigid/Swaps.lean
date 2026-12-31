import Edge.Rigid.Prime
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

open Alt

def Short (i j k l : N M) : Prop :=
  let t := fun x => τ i j (τ k l x)
  (∀ x, t (t x) = x) ∨ (∀ x, t (t (t x)) = x)

theorem short_share (a : i ≠ j) (b : i ≠ k) : Short i j i k := by
  by_cases e : j = k
  · subst k
    exact .inl fun x => by simp only [tau_sq]
  right
  intro x
  have braid (z : N M) : τ i j (τ i k (τ i j z)) = τ i k (τ i j (τ i k z)) := by
    rw [tau_comm i j i k,tau_a,tau_off (Ne.symm b) (Ne.symm e),tau_sq,
      tau_comm i k i j,tau_a,tau_off (Ne.symm a) e,tau_sq,tau_symm j k]
  dsimp only
  rw [braid,tau_sq,tau_sq,tau_sq]

theorem short (a : i ≠ j) (b : k ≠ l) : Short i j k l := by
  by_cases e : k = i
  · subst k;exact short_share a b
  by_cases u : l = i
  · subst l
    unfold Short
    rw [tau_symm k i]
    exact short_share a (Ne.symm b)
  by_cases v : k = j
  · subst k
    unfold Short
    rw [tau_symm i j]
    exact short_share (Ne.symm a) b
  by_cases w : l = j
  · subst l
    unfold Short
    rw [tau_symm i j,tau_symm k j]
    exact short_share (Ne.symm a) (Ne.symm b)
  left
  intro x
  dsimp only
  rw [tau_comm i j k l,tau_off e v,tau_off u w,tau_sq,tau_sq]

structure Character (n q : N M) (op : N M → N M → N M) (f : Fn M) : Prop where
  inside : Inside f
  bound : ∀ {i}, i < n → f i < q
  add : ∀ {i j}, i < n → j < n → f (op i j) = cyc q (f i) (f j)

variable {op : N M → N M → N M}

theorem Character.unit (a : Character n q op f) (l : i < n) (e : op i i = i) : f i = 0 := by
  have v := a.bound l
  have u := a.add l l
  rw [e] at u
  exact cyc_cancel v v (llt (zle _) v) (u.symm.trans (cyc_zero v).symm)

theorem short_zero (a : Prime q) (b : PrimeRow.six M < q) (v : 1 < n)
    (c : Character (order n) q (mul n) f) (m : i < order n)
    (h : (∀ x, act n i (act n i x) = x) ∨ (∀ x, act n i (act n i (act n i x)) = x)) :
    f i = 0 := by
  obtain ⟨y,u,t,e⟩ := units v
  have d := c.unit u (e _ u).1
  have w := mul_spec v m m
  have r := c.bound m
  have g : f (mul n i i) = step q (f i) (S 1) := by
    rw [step_next r,step_one r,c.add m m]
  have l : S (S (1 : N M)) < q := llt (Sle.mpr (ss.mpr (ss.mpr (ltS.mpr (zle _))))) b
  apply Classical.byContradiction
  intro k
  rcases h with h|h
  · have p := faithful v _ _ w.1 u fun x => by rw [← w.2,h,t]
    apply step_ne a r k (ltS.mpr (zle _)) (tll (next _) (.inr l))
    rw [←g,p,d]
  have z := mul_spec v w.1 m
  have p := faithful v _ _ z.1 u fun x => by rw [←z.2,←w.2,h,t]
  apply step_ne a r k (ltS.mpr (zle _)) l
  rw [step_next r,←g,←c.add w.1 m,p,d]

end Edge.Rigid
