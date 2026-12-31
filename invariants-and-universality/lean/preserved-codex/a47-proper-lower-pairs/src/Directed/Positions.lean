import Directed.Bank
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

set_option maxHeartbeats 110000
namespace Design
variable {d : Design M} {I : M.obj} {s₀ : Seed M} {F : Obs M}

/-- Assumptions on one draw, prior to either decoder. These are the
local alphabet identities, successful conversions and the individual
label and observation stability events at the two lists. -/
def Good (d : Design M) (J : Real M → M.obj) (F : Obs M)
    (R : Real M) (s : Seed M) :=
  Nonempty (d.Chart s) ∧ d.Valid s ∧ d.root s = R ∧ d.Active s ∧
    (∀ i, J (leftAt s i) = J s.base ∧ Same (F (leftAt s i)) (F s.base)) ∧
    (∀ i, J (d.rightAt s i) = J s.base ∧ Same (F (d.rightAt s i)) (F s.base))

theorem Good.coherent (w : d.Good J F R s₀) (r : Root J P s₀.base R) :
    d.Coherent J P s₀ := by
  obtain ⟨_,_,e,_,a,b⟩ := w
  exact ⟨by rw [e]; exact r,fun i => (a i).1,fun i => (b i).1⟩

theorem Good.distinct (h : High J P C) (b : TLe C (entry M I i))
    (r : Root J P (entry M I i) R) (w : d.Good J F R (d.batch I R Z i)) (side : N M) :
    ThinRows.Distinct (d.rows I R Z) (cp i side) := by
  obtain ⟨_,a,c⟩ := (Classical.choice w.1).separate h w.2.1 b (w.coherent r)
  intro j k e
  apply Classical.byContradiction
  intro z
  simp only [rows,lo_cp,hi_cp] at e
  split at e
  · exact (a j k z).1 e
  exact (c j k z).1 e

theorem disjoint (h : High J P C)
    (u : ∀ i, i < n → TLe C (entry M I i) ∧ Root J P (entry M I i) R)
    (w : ∀ i, i < n → d.Good J F R (d.batch I R Z i))
    (a : i < n) (b : j < n) (v : degree (d.saved I R Z i s k) = degree (d.saved I R Z j t l)) :
    i = j ∧ s = t ∧ k = l := by
  obtain ⟨p,q⟩ := ThinRows.separate (d.rowsD I R Z)
    ((w i a).distinct h (u i a).1 (u i a).2 s)
    ((w j b).distinct h (u j b).1 (u j b).2 t) v
  exact ⟨(cp_inj p).1,(cp_inj p).2,q⟩

theorem Good.retains (w : d.Good J F R (d.batch I R Z i)) (k) :
    TLe (entry M I i) (d.retained I R Z i k) ∧ J (d.retained I R Z i k) = J (entry M I i) ∧
    Same (F (d.retained I R Z i k)) (F (entry M I i)) := by
  rw [retained]
  split
  · rw [saved_left]
    exact ⟨join_l _ _,w.2.2.2.2.1 _⟩
  rw [saved_right]
  exact ⟨join_l _ _,w.2.2.2.2.2 _⟩

end Design
end Directed
