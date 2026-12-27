import OptSelect824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {C Q V S T p f W E d q : M.obj}

include h
theorem projection_selection (z : choice M) (cp : code M p) :
    positive M (fun r => ∃ x, real M x ∧ I M p x r) ↔ selectsOn M (I M p) := by
  refine ⟨IU824Pick.positive_piece h z cp,?_⟩
  rintro ⟨b,g,c,m,k⟩ n
  exact c.2 (null_sub n fun x rx s => ⟨_,Word.image m.1 rx,k _ rx s⟩)

theorem positive_iff_name (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (b : randomName M Q S) (cp : code M p) :
    positive M (fun r => ∃ x, real M x ∧ I M p x r) ↔ possible h Q V p S :=
  (projection_selection h z cp).trans (selection_iff h z wo t cp b).symm

theorem positive_counterplay (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (b : randomName M Q S) {side : Bool}
    (cq : code M q) (a : ∀ x r, real M x → real M r →
      (I M q x r ↔ defeat h W E p d x r (M.app f r) side))
    (l : positive M (lossSet h W E p d f side)) :
    ∃ u g R, condition M u ∧ codedMap M g ∧ namesReal M Q R g ∧
      (∀ r, real M r → event M u r → defeat h W E p d (M.app g r) r (M.app f r) side) ∧
      forcesTest h Q V q R S u := by
  have y : positive M (fun r => ∃ x, real M x ∧ I M q x r) := by
    intro n
    apply l
    refine null_sub n ?_
    rintro r rr ⟨x,rx,k⟩
    exact ⟨x,rx,(a _ _ rx rr).mpr k⟩
  obtain ⟨u,g,c,m,v⟩ := (projection_selection h z cq).mp y
  obtain ⟨R,r⟩ := name_of_read h z wo t m
  exact ⟨u,g,R,c,m,r,fun _ rr e => (a _ _ (Word.image m.1 rr) rr).mp (v _ rr e),
    (random_test h z wo t cq r b c.1).mpr (ae_of h v)⟩

theorem defeat_iff_name (z : choice M) (wo : ∀ D, ∃ L, wellOrder M D L)
    (t : classes M C Q V) (b : randomName M Q S) {side : Bool}
    (cq : code M q) (a : ∀ x r, real M x → real M r →
      (I M q x r ↔ defeat h W E p d x r (M.app f r) side)) :
    positive M (lossSet h W E p d f side) ↔ possible h Q V q S := by
  rw [← positive_iff_name h z wo t b cq]
  have e (r) (rr : real M r) : lossSet h W E p d f side r ↔ ∃ x, real M x ∧ I M q x r :=
    exists_congr fun x => and_congr_right fun rx => (a x r rx rr).symm
  exact ⟨fun l n => l (null_sub n fun _ rr => (e _ rr).mp),
    fun l n => l (null_sub n fun _ rr => (e _ rr).mpr)⟩
end Brief824.Degree
