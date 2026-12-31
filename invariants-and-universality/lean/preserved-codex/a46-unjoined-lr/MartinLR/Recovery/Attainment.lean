import MartinLR.Recovery.Volume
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

variable {f g l j : Real M → Real M}

theorem moving_graph (a : Reader x f) (b : Reader x g) (u : Reader x l) (v : Reader x j) :
    EffectivelyClosed x (fun z => Move (f z) (g z) (l z) (j z)) := by
  obtain ⟨L,p,q⟩ := a.window
  obtain ⟨T,k,w⟩ := b.window
  obtain ⟨U,d,r⟩ := u.window
  obtain ⟨V,e,s⟩ := v.window
  apply compact_checks (G:=fun n z => Cell (f z) (g z) (l z) (j z) n)
    ((p.add k).add (d.add e))
  · intro i z y h t
    have m := h.mono (leP ..)
    have n := h.mono (leQ ..)
    unfold Cell
    rw [←rank_agree (q _ _ _ (m.mono (leP ..))),←rank_agree (w _ _ _ (m.mono (leQ ..))),
      ←rank_agree (r _ _ _ (n.mono (leP ..))),←rank_agree (s _ _ _ (n.mono (leQ ..)))]
    exact t
  exact boxPC (shiftPC (kon 1) ident.right)
    (accessible_rank (a.scans (sampleAccess ident.left)) ident.right)
    (accessible_rank (b.scans (sampleAccess ident.left)) ident.right)
    (accessible_rank (u.scans (sampleAccess ident.left)) ident.right)
    (accessible_rank (v.scans (sampleAccess ident.left)) ident.right)

def Shift (s : Real M) := Lift (evenPart (evenPart s)) (oddPart (evenPart s))

theorem part_le (s : Real M) : TLe (evenPart s) s ∧ TLe (oddPart s) s := by
  have h := And.intro (join_l (evenPart s) (oddPart s)) (join_r (evenPart s) (oddPart s))
  rwa [join_parts] at h

theorem shift_closed (x s : Real M) : EffectivelyClosed (join x s) (Shift s) := by
  have h := (part_le s).1.trans (join_r x s)
  exact lift_closed ((part_le _).1.trans h) ((part_le _).2.trans h)

def Pulled (P : Real M → Prop) (w : Real M) :=
  Back (Shift (oddPart w)) (SectionAt P (oddPart w)) (evenPart w)

theorem section_pulled (P : Real M → Prop) (s : Real M) :
    SectionAt (Pulled P) s = Back (Shift s) (SectionAt P s) := by
  funext z
  simp only [SectionAt,Pulled,odd_join,even_join]

theorem pulled_closed (d : EffectivelyClosed x P) : EffectivelyClosed x (Pulled P) := by
  let a := Reader.self x
  let r := a.even.odd.even
  have y := moving_graph r.even r.odd a.odd.even a.even.even.even
  have u := reader_equal a.odd.odd a.even.even.odd
  have t := (a.odd.weave a.even.odd).pull d
  have v := project_join (ec_inter (ec_inter y u) t)
  simp only [id,odd_join,even_join] at v
  unfold Pulled Back SectionAt Shift Lift
  simpa only [odd_join,even_join] using v

theorem outer_shift (o : AddressOrder M) (d : EffectivelyClosed x P)
    (v : ∀ s, Outside x s → ∃ m, MartinLof (join x s) m ∧
      Least (Blocks LexLE o.Lex) (SectionAt P s) m) :
    ∃ z, MarkAt (Blocks LexLE o.Lex) x z ∧ Positive (Allow x (Pulled P) z) ∧
      ∀ s, Allow x (Pulled P) z s → ∃ m, MartinLof (join x s) m ∧
        Least (Blocks LexLE o.Lex) (SectionAt P s) m ∧ Shift s (join m z) :=
  outer_pullback (pulled_closed d) o (fun s _ => section_pulled P s)
    (fun s _ => ⟨shift_closed x s,lift_volume _ _,lift_reflects _ _ _ o.Lex⟩) v
end Triangle
end MartinLR.Recovery
