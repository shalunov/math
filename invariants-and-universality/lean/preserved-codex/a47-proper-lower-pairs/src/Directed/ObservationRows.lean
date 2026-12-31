import Directed.PaidUnion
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}

/-- An approximate observation restricted to the source event D.
Outside one small error for each j the row contains the genuine
length-j observation code on D and is empty off D. -/
structure RowsAt (F : Real M → Real M) (D : Real M → Prop) (f : Fn M)
    (R : N M → N M → Real M → Prop) : Prop where
  level : Inside f
  test : Requests M R
  clopen : ∀ j v, Local (f j) (R j v)
  disjoint : ∀ j, Disjoint (R j)
  correct : ∀ j, Thin (fun x => ¬∀ v, R j v x ↔ D x ∧ v = Cyl (F x) j) (S j)

theorem rowD (g : Requests M R) (j : N M) : ChoiceDef M (R j) := fun v x => g (Num.const j) v x

theorem raw_row {T : N M → Real M → Real M} (h : Inside f) (t : Fits f k T)
    (q : i < k) : RowsAt (T i) (fun _ => True) (span f) (fun j => cell f j i) where
  level := graph_exists (spanD h (Num.norm (V.root M)))
  test := fun j v x => cellD h j (Num.const _) v x
  clopen := fun j => cellL f j i
  disjoint := fun _ _ _ _ a b => Eq.trans (Eq.symm a) b
  correct := by
    intro j
    apply (t j).sub
    intro x n w
    apply n
    intro v
    unfold cell
    rw [w i q]
    exact ⟨fun a => ⟨trivial,a.symm⟩,fun a => a.2.symm⟩

theorem row_on (h : RowsAt F D f R) (d : Region M E) (u : Local L E) :
    RowsAt F (meet D E) (fun j => plus L (f j)) (fun j v => meet (R j v) E) where
  level := graph_exists ((Num.const L).add ((FnV.fixed h.level).call (Num.norm (V.root M))))
  test := fun j v x => (h.test j v x).and (d x)
  clopen := fun j v => meetL ((h.clopen j v).upward (leQ _ _)) (u.upward (leP _ _))
  disjoint := fun j _ _ _ a b => h.disjoint j _ _ _ a.1 b.1
  correct := by
    intro j
    apply (h.correct j).sub
    intro x n w
    apply n
    intro v
    unfold meet
    rw [w]
    exact ⟨fun z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩,fun z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩⟩

def supports (f : Fn M) (R : N M → N M → Real M → Prop)
    (E : Real M → Prop) (α β j v : N M) :=
  Paid (R j v) E α β (f j)

theorem supportsD (h : RowsAt F D f R) (u : Region M E) (α β : N M) :
    SeqDef M (supports f R E α β) := by
  intro Γ A j₁ v₁ j v
  let l := (FnV.fixed h.level).call j
  let y := RV.view (V.last A.up)
  have z := h.test j.up.up v.up.up y
  exact (timesD (Num.const α) (measureD (P:=fun w => R (j₁ w) (v₁ w)) l z)).le
    (timesD (Num.const β) (measureD (P:=fun w => meet (R (j₁ w) (v₁ w)) E) l (z.and (u y))))

end Predictor

end Directed
