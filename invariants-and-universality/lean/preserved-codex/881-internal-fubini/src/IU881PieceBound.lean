import IU881Signals
/-! The longest surviving first prefix pays for all earlier charges.
No point is chosen simultaneously from an uncountable family. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO
variable {W C : Real M} {p : Real M → Real M → Prop}

def lives (W : Real M) (X : M.obj) (n : N M) :=
  ∃ z : Real M, ¬ OpenAt W 0 z ∧ same n X z.v

theorem liveD (W : Real M) (X : M.obj) (d : Num A i) :
    D A fun t => lives W X (i t) := by
  unfold lives; repeat' first | with_reducible apply openD | with_reducible apply sameD | fs881

theorem longest (W : Real M) (X : M.obj) (n : N M) :
    ∃ z : Real M, ∀ i, i ≤ n → lives W X i → ¬OpenAt W 0 z ∧ same i X z.v := by
  apply D.ind (r:=fun n => ∃ z : Real M, ∀ i, i ≤ n → lives W X i →
    ¬ OpenAt W 0 z ∧ same i X z.v) _ _ _ n
  · repeat' first | with_reducible apply liveD | with_reducible apply openD |
      with_reducible apply sameD | fs881
  · by_cases h : lives W X 0
    · obtain ⟨z,u,v⟩ := h
      exact ⟨z,fun _ t _ => ⟨u,v.mono t⟩⟩
    · exact ⟨zeroTape M,fun i t a => (h ((anti t (zle _)) ▸ a)).elim⟩
  · rintro m ⟨z,t⟩
    by_cases h : lives W X (S m)
    · obtain ⟨y,u,v⟩ := h
      exact ⟨y,fun _ a _ => ⟨u,v.mono a⟩⟩
    · refine ⟨z,fun i a e => ?_⟩
      rcases a with a|a
      · exact (h (a ▸ e)).elim
      · exact t i (ltS.mp a) e

theorem signal_paid (d : binaryD p) (r : Piece (requested M p) W C) (k n : N M)
    (X : M.obj) : ∃ O, budget M O k ∧ ∀ Y, M.mem Y (vertical (announced W C k) X n) →
      seen M O Y n := by
  obtain ⟨z,hz⟩ := longest W X n
  by_cases good : OpenAt W 0 z
  · refine ⟨M.empty,?_,fun Y h => ?_⟩
    · have no (x : M.obj) (m : N M) : ¬ seen M M.empty x m := by
        rintro ⟨_,_,_,_,a,_⟩; exact M.empty_spec _ a
      exact fun _ => ⟨M.empty,fun _ a => (no _ _ a).elim,fun _ _ a => (no _ _ a).elim⟩
    · obtain ⟨i,le,_,u,hu,t,_⟩ := signal_at ((vert_mem _ _ _ _).mp h).2
      exact ((hz i le ⟨u,hu,t⟩).1 good).elim
  obtain ⟨b,v,e⟩ := r z good
  refine ⟨_,((requested_at d _ _).mp v k).1,fun Y h => ?_⟩
  obtain ⟨s,t⟩ := (vert_mem _ _ _ _).mp h
  obtain ⟨i,le,_,u,hu,a,l,w,j,g,c⟩ := signal_at t
  have y := (hz i le ⟨u,hu,a⟩).2
  have m := stageL _ _ _ u z (as_agree (a.rev.chain y)) c
  refine ⟨s,l,ll j le,w,(unpack_word _ g.1).mpr
    ((row_spec _ _ _).mpr ((is_bit _ _).mpr ((e _).mpr (stage_open _ m)))),g⟩

theorem piece_budget (d : binaryD p) (r : Piece (requested M p) W C) (k : N M) :
    budget M (announced W C (S k)) k := by
  apply price
  rintro n ⟨w,e⟩
  have h := e.1
  rw [← unweave ((in_words _ _).mpr h)] at e
  obtain ⟨i,u,v⟩ := signal_at e
  refine ⟨ll v.1 u,fun m a x _ => ?_⟩
  obtain ⟨O,b,g⟩ := signal_paid d r (S k) n x
  obtain ⟨f,h,j⟩ := b m
  rw [← a] at h j
  exact ⟨f,fun _ t => (in_words _ _).mpr (h _ (g _ t)),
    fun _ _ s t => j _ _ (g _ s) (g _ t)⟩

theorem one_piece (d : binaryD p) (r : Piece (requested M p) W C) :
    joint fun x y => OpenAt W 0 x ∨ p x y := by
  intro k
  refine ⟨_,piece_budget d r k,fun z h => ?_⟩
  obtain ⟨m,t⟩ := piece_hit d r (S k) (frontTape z) (backTape z)
    (fun e => h (.inl e)) (fun e => h (.inr e))
  rw [join_tapes] at t
  exact ⟨m,t⟩

end IU881.Freeze
