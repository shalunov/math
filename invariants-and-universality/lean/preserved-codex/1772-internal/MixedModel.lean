import MixedOne
/-! The generic interpretation interface is atomic. In particular
there is no assumed graph truth lemma. A canonical quotient is given. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}


variable {m : Mode r} {a b : PosetRO P}
variable {U D T H E x y z w R : Name (PosetRO P)}


def Point.Prime (W : Point P) : Prop := ∀ a b, W.sees (a ⊔ b) → W.sees a ∨ W.sees b

def decisions (a : B) : Set P := {p | condition p ≤ a ∨ condition p ≤ aᶜ}

theorem Generic.prime {ground : Set (Set P)} (g : Generic P ground)
    (h : ∀ a, decisions a ∈ ground) : g.point.Prime := by
  intro a b hab
  obtain ⟨p,hp,hdec⟩ := g.meets _ (h a) (IU1637.decide_below a)
  rcases hdec with yes|no
  · exact Or.inl ⟨p,hp,yes⟩
  · refine Or.inr (g.point.up ?_ (g.point.meet hab (show g.point.sees aᶜ from ⟨p,hp,no⟩)))
    rw [inf_sup_right,inf_compl_eq_bot,bot_sup_eq]
    exact inf_le_left

variable {W : Point P}
structure Model (W : Point P) where
  Obj : Type (u+1)
  eval : N → Obj
  onto : Function.Surjective eval
  eq : ∀ s t, eval s = eval t ↔ W.sees (beq s t)
  belongs : Obj → Obj → Prop
  member : ∀ s t, belongs (eval s) (eval t) ↔ W.sees (mem s t)
  ordered : Obj → Obj → Obj
  pairEq : ∀ s t, ordered (eval s) (eval t) = eval (pair s t)

def Point.eqv (W : Point P) : Setoid N where
  r s t := W.sees (beq s t)
  iseqv := ⟨fun _ => W.up (same _ _) W.top,fun h => W.up (beq_symm _ _).le h,
    fun h k => W.up (beq_trans _ _ _) (W.meet h k)⟩

def Point.model (W : Point P) : Model W where
  Obj := Quotient W.eqv
  eval := Quotient.mk W.eqv
  onto := Quotient.mk_surjective
  eq _ _ := ⟨Quotient.exact,fun e => Quotient.sound e⟩
  belongs := Quotient.lift₂ (fun s t => W.sees (mem s t)) (by
    intro x y z w h k
    change W.sees (beq x z) at h
    change W.sees (beq y w) at k
    apply propext
    exact ⟨fun hx => W.up (transport (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) inf_le_right) (W.meet (W.meet h k) hx),
      fun hz => W.up (transport (flipEq (inf_le_left.trans inf_le_left))
        (flipEq (inf_le_left.trans inf_le_right)) inf_le_right) (W.meet (W.meet h k) hz)⟩)
  member _ _ := Iff.rfl
  ordered := Quotient.lift₂ (fun s t => Quotient.mk W.eqv (pair s t)) (by
    intro x y z w h k
    change W.sees (beq x z) at h
    change W.sees (beq y w) at k
    exact Quotient.sound (show W.sees (beq (pair x y) (pair z w)) from
      W.up (pair_congr inf_le_left inf_le_right) (W.meet h k)))
  pairEq _ _ := rfl

namespace Model
variable (A : Model W)
def link (D x y : A.Obj) : Prop := A.belongs (A.ordered x y) D
def close (U D : A.Obj) : ℕ → A.Obj → A.Obj → Prop
  | 0, x, y => x = y
  | n+1, x, y => close U D n x y ∨ ∃ z, A.belongs z U ∧ A.link D x z ∧ close U D n z y

theorem link_eval : A.link (A.eval D) (A.eval x) (A.eval y) ↔ W.sees (mem (pair x y) D) := by
  rw [link,A.pairEq,A.member]

theorem walk_eval (prime : W.Prime) (n : ℕ) :
    A.close (A.eval U) (A.eval D) n (A.eval x) (A.eval y) ↔ W.sees (walk U D n x y) := by
  induction n generalizing x with
  | zero => exact A.eq x y
  | succ n ih =>
    rw [close,walk]
    constructor
    · rintro (h|⟨z,hz,hk,hd⟩)
      · exact W.up le_sup_left ((ih).mp h)
      · obtain ⟨z,rfl⟩ := A.onto z
        exact W.up (le_trans (le_iSup_of_le z le_rfl) le_sup_right)
          (W.meet (W.meet ((A.member _ _).mp hz) (A.link_eval.mp hk)) (ih.mp hd))
    · intro h
      rcases prime _ _ h with hx|hz
      · exact Or.inl (ih.mpr hx)
      · obtain ⟨z,he⟩ := selectOne (fun z =>
          mem z U ⊓ mem (pair x z) D ⊓ walk U D n z y)
          (fun i j b hb ei => le_inf (le_inf
            (transport (flipEq ei) (same _ _) (hb.trans (inf_le_left.trans inf_le_left)))
            (transport (pair_congr (same _ _) (flipEq ei)) (same _ _)
              (hb.trans (inf_le_left.trans inf_le_right))))
            (walk_sub (same _ _) (same _ _) (flipEq ei) (same _ _) n (hb.trans inf_le_right)))
        have t := W.up he hz
        exact Or.inr ⟨A.eval z,(A.member _ _).mpr (W.up (inf_le_left.trans inf_le_left) t),
          A.link_eval.mpr (W.up (inf_le_left.trans inf_le_right) t),ih.mpr (W.up inf_le_right t)⟩
end Model
end MixedBV.Internal
end
