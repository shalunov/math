import MartinLR.Recovery.PricedCone
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {I J K : Γ → N M} {C : Γ → Real M}

def Common (s : Real M) (k n : N M) (c : Real M) (w : N M) :=
  ∀ y, Cell (evenPart c) (oddPart c) y s n → Cyl y k = w

theorem commonD (s : Real M) (k : N M) (n : Num A I) (c : RV A C) (w : Num A J) :
    D A (fun z => Common s k (I z) (C z) (J z)) := by
  apply allR
  let y := RV.view (V.last A)
  exact (cellD (evenD c.up) (oddD c.up) y (RV.const s) n.up).imp
    ((cylD y (Num.const k)).eq w.up)

theorem common_local (s : Real M) (k w : N M) (u : Agree c t (ev n)) :
    Common s k n c w = Common s k n t w := by
  unfold Common Cell
  obtain ⟨p,q⟩ := split_agree u
  rw [rank_agree p,rank_agree q]

theorem common_grows (a : Common s k n c w) (l : n ≤ i) :
    Common s k i c w := fun _ t => a _ (cell_ancestor l t)

/-- At a random image, one finite cell comparison settles the entire
chosen prefix, including every possible expansion on the closed graph. -/
theorem stable_at (u : Move (evenPart c) (oddPart c) y s) (v : MartinLof x y) (k : N M) :
    ∃ n, Common s k n c (Cyl y k) := by
  let F := fun n z => ¬Cell (evenPart c) (oddPart c) z s n ∨
    (k ≤ n ∧ Cyl z k = Cyl y k)
  have a : ChoiceDef M F := fun n z =>
    (cellD (RV.const _) (RV.const _) z (RV.const _) n).neg.or
    (((Num.const k).le n).and ((cylD z (Num.const _)).eq (Num.const _)))
  have l (n) : Local n (F n) := by
    intro p q l
    apply Or.imp
    · unfold Cell
      rw [rank_agree l]
      exact id
    exact fun t => ⟨t.1,(cyl_eq (l.mono t.1)).symm.trans t.2⟩
  have b (m n) (g : m ≤ n) (z : Real M) : F m z → F n z :=
    Or.imp (fun h t => h (cell_ancestor g t)) (fun h => ⟨ll h.1 g,h.2⟩)
  have t (z) : ∃ n, F n z := by
    by_cases e : Move (evenPart c) (oddPart c) z s
    · exact ⟨k,.inr ⟨refl _,by rw [move_functional u e v]⟩⟩
    obtain ⟨n,p⟩ := Classical.not_forall.mp e
    exact ⟨n,.inl p⟩
  obtain ⟨n,p⟩ := bounded_stage a l b t
  exact ⟨n,fun z r => ((p z).resolve_left (not_not.mpr r)).2⟩

end Triangle
end MartinLR.Recovery
