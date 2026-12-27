import Z8111Match

/-! Every legal response after the matching letter is available in the announced tree. The answer may have many certificates. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Fixed
universe u
variable {M : Model.{u}}
open Classical
open Reachability
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {b e : Γ → M.obj} {i j : Γ → N M}
variable {T L : Tree M} {B F G H P Q R U W X a f g h p s t w x y z : M.obj} {k n m l : N M}
variable {c : ClosedPayoff T P}


theorem Announcement.extension (d : Announcement c k s g z a Q w f) :
    Below T g f := by
  have m := Challenge.child (T:=T) d.prefix_node d.legal
  rw [d.prefix_length,← d.stem] at m
  exact m

theorem Announcement.original (d : Announcement c k s g z a Q w f)
    (u : M.mem x T.alphabet) :
    M.mem (snoc f (reply k) x) (carried T z (ask k)) ↔
      M.mem (snoc f (reply k) x) T.nodes := by
  have t := d.stem_legal
  rw [d.retained] at t
  rw [d.retained,← d.stem_length]
  exact residual_move (full_pruned T) t d.extension u

theorem Announcement.fair (d : Announcement c k s g z a Q w f)
    (u : M.mem x T.alphabet) :
    M.mem (snoc f (reply k) x) Q ↔ M.mem (snoc f (reply k) x) (carried T z (ask k)) := by
  rw [← d.stem_length]
  exact second_root d.second u

theorem Announcement.reply_iff (d : Announcement c k s g z a Q w f) (x R : M.obj) :
    M.mem (snoc w (reply k) (M.ordered x R)) (arena c k).nodes ↔
      M.mem x T.alphabet ∧ M.mem (snoc f (reply k) x) Q ∧ Answer T P Q (snoc f (reply k) x) R := by
  have j := arena_snoc c k d.next_node x R
  dsimp only at j
  rw [d.next_length,d.next_carried,d.next_plain,rule_reply] at j
  exact j

def CanAnswer (c : ClosedPayoff T P) (k : N M) (Q w f x : M.obj) :=
  M.mem (snoc f (reply k) x) Q ∧ ∃ R,
    Answer T P Q (snoc f (reply k) x) R ∧
    Rule T P k (reply k) Q (snoc f (reply k) x) R ∧
    M.mem (M.ordered x R) (arena c k).alphabet ∧
    M.mem (snoc w (reply k) (M.ordered x R)) (arena c k).nodes

theorem Announcement.respond (d : Announcement c k s g z a Q w f)
    (u : M.mem x T.alphabet) (b : M.mem (snoc f (reply k) x) (carried T z (ask k))) :
    CanAnswer c k Q w f x := by
  have t := (d.fair u).mpr b
  obtain ⟨R,r⟩ := answer_exists c d.second.1 t
  have j := (rule_reply T P k Q _ R).mpr ⟨t,r⟩
  exact ⟨t,R,r,j,pair_letter u (rule_retains d.second.1 j).1.sub,
    (d.reply_iff _ _).mpr ⟨u,t,r⟩⟩

theorem Shared.next (d : Shared c k s h z a Q w f) (u : M.mem h T.nodes)
    (l : finish k ≤ depth T h) (m : Matched k h a) :
    CanAnswer c k Q w f (read M h (reply k).v) := by
  have b := (finite_node (T:=T) u).split (n:=reply k) (sub_of_le l)
  rw [d.matched.mp m] at b
  have o : M.mem (read M h (reply k).v) T.alphabet :=
    (finite_node (T:=T) u).2 _ (Sle.mp l)
  apply d.readback.respond o
  apply (d.readback.original o).mpr
  rw [← b]
  exact T.closed _ u _ l

end IU8111DC.TreeGame.Challenge.Fixed
