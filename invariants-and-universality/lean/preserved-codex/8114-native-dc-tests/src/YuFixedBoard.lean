import YuFamily

/-! A single fixed board suffices for the local obstruction. This file
does not postulate or assert determinacy, saturation, or Borel coding.
Its three alternatives make the missing global steps explicit. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114.Program
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f : Real M → Real M} {F : M.obj} {s : Fn M}

theorem escape_output (d : ∀ a r, Member M F a r ↔ degree (f a) = degree r)
    (u : Inside s) (w : Escapes M F (S 1) (ev 1) s) (x : Real M) :
    degree (f (after (code s) x)) = degree (candidate f (code s) x) ∧
      MartinLof x (candidate f (code s) x) ∧
      ∀ i, i < index x (f (after (code s) x)) → ¬Passes x (f (after (code s) x)) i := by
  have t : TLe (code s) (after (code s) x) := (join_r x _).trans (le_jump _)
  obtain ⟨U,_,h,b,z⟩ := relative_layer x (code s)
  have q : ¬Covers M F (after (code s) x) U :=
    fun p => refute_escape w (codeRead u t) ⟨U,p,h,refine_cap b⟩
  obtain ⟨y,m⟩ := Classical.not_forall.mp q
  have r : Member M F (after (code s) x) y := not_not.mp fun l => m fun e => (l e).elim
  exact ((least_program _ _).mp ⟨y,(d _ _).mp r,z y fun g => m fun _ => g⟩).2

theorem three_quarters (M : Model.{u}) : S (ev (1 : N M)) < pow (S 1) := by
  rw [pow,stretch_s,show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero]
  exact evlt (by rw [ps,p0]; exact next _)

theorem fixed_board_alternatives (hf : Field (fun x => (f x).v)) (hi : Invariant f) :
    ∃ F : M.obj,
      (∀ z, M.mem z F ↔ ∃ a r : Real M,
        z = M.ordered (degree a) r.v ∧ degree (f a) = degree r) ∧
      (∀ a r, Member M F a r ↔ degree (f a) = degree r) ∧
      ( (∃ c : Real M, Field (fun x => (candidate f c x).v) ∧ Invariant (candidate f c) ∧
          ∀ x, degree (f (after c x)) = degree (candidate f c x) ∧
            MartinLof x (candidate f c x) ∧
            ∀ i, i < index x (f (after c x)) → ¬Passes x (f (after c x)) i)
        ∨ (∃ c U : Real M, Cap U (S 1) (S (ev 1)) ∧ S (ev (1 : N M)) < pow (S 1) ∧
          ∀ x, TLe c x → ∀ y, degree (f x) = degree y → OpenAt U 0 y)
        ∨ ¬Decided M F (S 1) (ev 1)) := by
  obtain ⟨F,h,d⟩ := classes hf hi
  refine ⟨F,h,d,?_⟩
  by_cases a : Decided M F (S 1) (ev 1)
  · rcases a with ⟨s,u,w⟩|⟨s,u,w⟩
    · obtain ⟨c,U,v,b⟩ := block_gives_cover u w
      exact .inr (.inl ⟨c,U,b,three_quarters M,fun x g y e => v x g y ((d x y).mpr e)⟩)
    have e := escape_output d u w
    refine .inl ⟨code s,candidate_field hf _,?_,e⟩
    intro x y r
    exact (e x).1.symm.trans ((hi _ _ (after_invariant _ x y r)).trans (e y).1)
  exact .inr (.inr a)

end IU8114.Program
