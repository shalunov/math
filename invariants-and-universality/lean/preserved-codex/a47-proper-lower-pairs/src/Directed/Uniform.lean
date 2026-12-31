import Directed.Columns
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

variable {g : Arithmetic M} {D₀ : Design M}

theorem multiply_step (B : Real M) (a : Inside r₀) (b : Inside x₀) (c : Inside u) (d : Inside v)
    (al : r₀ k < g.size k) (bl : x₀ k < g.size k) (cl : u k < g.size k) (dl : v k < g.size k)
    (p : SamePrefix k r₀ u) (q : SamePrefix k x₀ v)
    (e : r₀ k = u k ∨ x₀ k = v k) :
    translate g B r₀ x₀ k = translate g B u v k ↔ (r₀ k = u k ∧ x₀ k = v k) := by
  let t := tables g B
  let h := past u v k
  rw [translate,translate,past_same a b c d p q]
  constructor
  · intro f
    rcases e with e|e
    · refine ⟨e,?_⟩
      have w := t.right k h _ _ al bl
      rw [f,e,t.right _ _ _ _ cl dl] at w
      exact w.symm
    refine ⟨?_,e⟩
    have w := t.left k h _ _ al bl
    rw [f,e,t.left _ _ _ _ cl dl] at w
    exact w.symm
  rintro ⟨l,m⟩
  rw [l,m]

def other (g : Arithmetic M) (B : Real M) (r : Fn M) (j : N M) (x : Fn M) :=
  turn g r j (translate g B r x)

theorem right_transport (a : Inside r₀) (l : Range g r₀) (B : Real M) (j : N M) :
    Transport g (other g B r₀ j) := by
  refine ⟨fun v => turnD g j (FnV.fixed a) (translateD g B (FnV.fixed a) v),
    fun _ k _ m => turn_bound _ _ _ _ _ ((tables g B).bounded _ _ _ _ (l k) m),?_⟩
  intro x y k b d m n q
  unfold other
  rw [turn_step a a g j (fun _ _ => rfl),
    multiply_step B a b a d (l k) m (l k) n (fun _ _ => rfl) q (.inl rfl)]
  exact ⟨And.right,fun e => ⟨rfl,e⟩⟩

/-- With the *transformed* input fixed at z, vary the label r.
The untransformed x therefore depends on r. -/
def conditional (g : Arithmetic M) (B : Real M) (z : Fn M) (i j : N M) (r : Fn M) :=
  other g B r j (turn g r i z)

theorem conditional_transport (b : Inside x₀) (m : Range g x₀) (B : Real M) (i j : N M) :
    Transport g (conditional g B x₀ i j) := by
  refine ⟨fun a => turnD g j a (translateD g B a (turnD g i a (FnV.fixed b))),
    fun r k _ l => turn_bound g r _ j k ((tables g B).bounded _ _ _ _ l (turn_bound _ _ _ _ _ (m k))),?_⟩
  intro r u k a c l n p
  have h := (turn_step a c g i p x₀ x₀).mpr rfl
  unfold conditional other
  rw [turn_step a c g j p,
    multiply_step B a (turn_inside a b g i) c (turn_inside c b g i) l (turn_bound _ _ _ _ _ (m k))
      n (turn_bound _ _ _ _ _ (m k)) p (turn_prefix a c g i p x₀) (.inr h)]
  exact ⟨And.left,fun e => ⟨e,h⟩⟩

theorem conditional_at (a : Inside r₀) (g : Arithmetic M) (B : Real M) (x : Fn M) (i j : N M) :
    conditional g B (turn g r₀ i x) i j r₀ = other g B r₀ j x := by
  rw [conditional,turn_eq a,turn_eq a,spin_cancel]

/-- Exact counts for each marginal and the conditional output, at every
internal prefix depth and for arbitrary internally coded word events. -/
theorem uniform (a : Inside r₀) (l : Range g r₀) (b : Inside x₀) (m : Range g x₀)
    (B : Real M) (i j n : N M) {E : N M → Prop} (h : LocalPred M E) :
    tally g n (fun w => E (imageWord (turn g r₀ i) n w)) = tally g n E ∧
    tally g n (fun w => E (imageWord (other g B r₀ j) n w)) = tally g n E ∧
    tally g n (fun w => E (imageWord (conditional g B x₀ i j) n w)) = tally g n E :=
  ⟨((left_transport a g i).reorder n).preserve h,((right_transport a l B j).reorder n).preserve h,
    ((conditional_transport b m B i j).reorder n).preserve h⟩

end Product

end Directed
