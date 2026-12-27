import IU891RandomStep

/-! The full sufficiency direction of inv:t:mixed, under the represented
normalized-word semantics. It uses the original forward function on
every tuple and tests all internal target events. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

theorem matched_readback (ad : AD M) (m : Matching W T R C)
    (e : ∀ p, At W.w W.n p → (M.mem p B ↔ M.mem (assemble T R C p) E)) :
    Holds W.w W.n B 0 M.empty ↔ Holds T.w T.n E 0 M.empty := by
  have a : Relates W T R C B E 0 := by
    apply backwards (r:=Relates W T R C B E) (fun d => relatesD W T R C B E d)
      (terminal_relation m e) _ (zle T.n)
    intro j h ih
    by_cases g : M.mem j.v T.tags
    · exact random_step ad m h g ih
    · exact category_step m ⟨h,g⟩ ih
  exact a 0 (zle W.n) (fun _ h => (lt0 _ h).elim)
    (fun _ => ⟨fun _ _ _ => zle _,fun _ => zle _⟩) _ (empty_at _) _ (empty_at _)
    (fun _ h => (lt0 _ h).elim)

/-- Every matching, including assignments of a single countable target
block into multiple source blocks, pushes the entire ordered law forward. -/
theorem forward_realizes (ad : AD M) (m : Matching W T R C) :
    Realizes M W.outcomes W.full T.outcomes T.full (forward W T R C) := by
  refine ⟨oldUltra (wordUltra W.valid),oldUltra (wordUltra T.valid),forward_maps m,fun E s => ?_⟩
  unfold Word.full wordLaw
  unfold Word.outcomes at s
  have sub : M.sub (pull M W.outcomes (forward W T R C) E) (tuples W.w W.n) := pull_sub _ _ _
  rw [mem_suffix,mem_suffix,and_iff_right s,and_iff_right sub]
  symm
  apply matched_readback ad m
  intro p hp
  have u : M.mem p W.outcomes := (mem_tuples _ _ _).mpr hp
  rw [mem_pull,and_iff_right u,forward,rd_graph (assembleV _ _ _ (V.root M)) u]

theorem ordered_matching_sufficiency (ad : AD M) (W T : Word M) :
    (∃ R C, Matching W T R C) → ∃ F, Realizes M W.outcomes W.full T.outcomes T.full F :=
  fun ⟨_,_,m⟩ => ⟨_,forward_realizes ad m⟩

end IU891.Ordered
