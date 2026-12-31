import MartinLR.Grid.Reservation
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 185000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Cut
open MartinLR.Hyp
variable {K : Real M} {r p ids : Fn M} {h : N M}

/-- Consecutive cuts on an actual root-to-leaf path. The second
    clause records the exact increment in address and the bit depth.
    The independent count of call identifiers need not be consecutive
    on this path. -/
def PathStep (K : Real M) (f r p ids : Fn M) (h i : N M) :=
  (∃ j, Last K (f i) j ∧ f (S i) = S j ∧
     r (S i) = r i+4*ids i+4*S j ∧ p (S i) = p i) ∨
  (Limit K (f i) ∧ r (S i) = r i+8 ∧
    p (S i) = p i+(childPlan (ids i) (r i) h).bits)

/-- A finite chain of immediate predecessor steps cannot delete the
    whole suffix order, even at nonstandard path lengths. -/
theorem limit_on_path (o : Full K) (u : Inside f)
    (a : f 0 = 0) (b : f n = S 0)
    (v : ∀ i, i < n → PathStep K f r p ids h i) :
    ∃ i, i < n ∧ Limit K (f i) := by
  obtain ⟨m,t⟩ := finite_bound u (S n)
  apply Classical.byContradiction
  intro z
  have d : below K (f n) m := by
    apply D.ind (r:=fun k => k ≤ n → below K (f k) m) _ _ _ n (refl _)
    · let i := Num.norm (V.root M)
      exact (i.le (Num.const _)).imp (belowD (RV.const _) ((FnV.fixed u).call i) (Num.const _))
    · exact fun _ => .inl a
    intro i ih w
    have q := Sle.mp w
    rcases v _ q with ⟨j,g,e,_⟩|c
    · rw [e]
      rcases (last_spec o g m).mp (ih (le_of_lt q)) with y|y
      · have k := t _ (ss.mpr q)
        rw [e,←y] at k
        exact False.elim (nlt k (next _))
      exact y
    exact False.elim (z ⟨_,q,c.1⟩)
  rw [b] at d
  exact o.2.2 _ (before.mp d)

theorem growing (u : Inside f) (v : ∀ i, i < n → f i ≤ f (S i))
    (a : j ≤ n) (b : k ≤ j) : f k ≤ f j := by
  apply D.ind (r:=fun i => i ≤ n → k ≤ i → f k ≤ f i) _ _ _ j a b
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (((Num.const _).le i).imp
      ((Num.const _).le ((FnV.fixed u).call i)))
  · intro _ l
    rcases l with e|e
    · rw [e]; exact refl _
    exact False.elim (lt0 _ e)
  intro i ih g t
  rcases t with e|e
  · rw [e]; exact refl _
  exact ll (ih (le_of_lt (Sle.mp g)) (ltS.mp e)) (v _ (Sle.mp g))

/-- Every leaf has relative size at most 2^(-r₀). -/
theorem leaf_depth (o : Full K) (u : Inside f) (s : Inside r) (t : Inside p)
    (a : f 0 = 0) (b : f n = S 0)
    (v : ∀ i, i < n → PathStep K f r p ids h i) :
    p 0+r 0 ≤ p n := by
  have g (i) (hi : i < n) : p i ≤ p (S i) ∧ r i ≤ r (S i) := by
    rcases v _ hi with ⟨j,_,_,e,w⟩|⟨_,e,w⟩
    · rw [w,e]
      exact ⟨refl _,ll (leP _ _) (leP _ _)⟩
    rw [w,e]
    exact ⟨leP _ _,leP _ _⟩
  obtain ⟨i,l,w⟩ := limit_on_path o u a b v
  rcases v _ l with ⟨j,hj,_⟩|⟨_,_,q⟩
  · obtain ⟨k,vk,t⟩ := w.2 _ hj.1
    exact False.elim (hj.2 _ vk t)
  have gp {j k} := (growing (j:=j) (k:=k) t (fun j e => (g j e).1))
  have gr {j k} := (growing (j:=j) (k:=k) s (fun j e => (g j e).2))
  refine ll ?_ (gp (refl _) (Sle.mpr l))
  rw [q]
  exact add_bound (gp (le_of_lt l) (zle _))
    (ll (gr (le_of_lt l) (zle _)) (childPlan _ _ _).long_split)
end Schedule.Cut

end MartinLR.Grid
