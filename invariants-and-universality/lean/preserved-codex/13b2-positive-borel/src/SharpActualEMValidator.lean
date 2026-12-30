import SharpActualEMWordCofinal
import SharpActualEMPointTheory
import SharpActualEMTailLimit
import SharpActualEMUniformCodes
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

def sharpEMBoundedMark (V : ZFCModel.{0}) (x : V.obj) : Prop := ∃ b, V.Ordinal b ∧ V.sub x b

/-- A sufficient internal test. Its witness proposes a pair of literal
word diagrams. Membership in the candidate class is witnessed in an actual marked
cut. The test checks all pairwise cuts and all internally finite tuples.
This does not assert that such a witness exists. -/
def sharpEMCheck (V : ZFCModel.{0}) (B w : V.obj) : Prop :=
  sharpEMTailTest V B (sharpEMWordPoint V B w)

/-- For an arbitrary set we check a marked coding of that very set.
For an ordinal-bounded input we test the supplied mark directly. -/
def sharpEMValidation (V : ZFCModel.{0}) (x y : V.obj) : Prop :=
  (sharpEMBoundedMark V x ∧ sharpEMCheck V x y) ∨
  (¬ sharpEMBoundedMark V x ∧ ∃ B w, y = V.ordered B w ∧ sharpEMCodes V B x ∧ sharpEMCheck V B w)

theorem sharp_actual_em_uniform_check (b w : Nat) :
    sharpEMUniform (fun V s => sharpEMCheck V (s b) (s w)) :=
  sharp_actual_em_uniform_tail_test (J := sharpEMWordPoint) sharp_actual_em_uniform_word_point b w

theorem sharp_actual_em_uniform_bounded_mark (x : Nat) :
    sharpEMUniform (fun V s => sharpEMBoundedMark V (s x)) := by
  unfold sharpEMBoundedMark
  apply sharpEMUniform.some
  exact (sharpEMUniform.ordinal 0).both (sharpEMUniform.sub (x+1) 0)

theorem sharp_actual_em_uniform_validation (x y : Nat) :
    sharpEMUniform (fun V s => sharpEMValidation V (s x) (s y)) := by
  unfold sharpEMValidation
  repeat first
    | apply sharp_actual_em_uniform_bounded_mark
    | apply sharp_actual_em_uniform_check
    | apply sharp_actual_em_uniform_codes
    | apply sharpEMUniform.orderedEq
    | apply sharpEMUniform.some
    | apply sharpEMUniform.either
    | apply sharpEMUniform.neg
    | apply sharpEMUniform.both

/-- One fixed membership formula for all models, with set first and
witness second. Only its soundness is claimed. -/
noncomputable def sharpEMValidator : Formula :=
  Classical.choose (sharp_actual_em_uniform_validation 0 1)

theorem sharp_actual_em_validation (V : ZFCModel.{0}) (x y : V.obj) :
    sharpEMValidator.holds V.mem (push x (V.env y)) ↔ sharpEMValidation V x y :=
  Classical.choose_spec (sharp_actual_em_uniform_validation 0 1) V (push x (V.env y))

theorem sharp_actual_em_witnesses_to_tails (V : ZFCModel.{0}) :
    ∀ B b, V.Ordinal b → V.sub B b → ∀ w, sharpEMValidator.holds V.mem (push B (V.env w)) →
      ∃ J, groundGood V B J := by
  intro B b ob sub w h
  rcases (sharp_actual_em_validation V B w).mp h with ⟨_,ok⟩|⟨bad,_⟩
  · exact ⟨_,sharp_actual_em_tail_sound ok⟩
  · exact (bad ⟨b,ob,sub⟩).elim

variable {V : ZFCModel.{0}} {x α X R β f B T u γ w : V.obj} {J : V.obj → Prop}

theorem sharp_actual_em_candidate (og : V.Ordinal γ) (bg : V.sub B γ)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) γ) :
    ∃ σ, (∃ i, J i ∧ sharpEMPoint V B (V.ordered γ σ) i) ∧
      ∀ j, sharpEMPoint V B (V.ordered γ σ) j →
        V.Ordinal j ∧ V.mem γ j ∧ ¬ ∃ k, V.mem k j ∧ j = V.succ k := by
  obtain ⟨σ,i,hi,point⟩ := sharp_actual_em_point_of_tail og bg tail
  have lim := sharp_actual_em_forcing_tail_limit bg tail hi
  refine ⟨σ,⟨i,hi,point⟩,fun j h => ?_⟩
  obtain ⟨_,_,oj,gj⟩ := sharp_actual_em_point_above h
  exact ⟨oj,gj,sharp_actual_em_point_limit point h lim⟩

theorem sharp_actual_em_check_above (og : V.Ordinal γ) (bg : V.sub B γ)
    (ok : sharpEMCheck V B w) :
    forcingTail V (sharpLiteralConstructible V B)
      (fun i => sharpEMWordPoint V B w i ∧ V.mem γ i) (fun z => z = B) γ :=
  sharp_actual_em_receiver_above (sharp_actual_em_tail_sound ok) og bg

theorem sharp_actual_em_validator_bounded (h : sharpEMBoundedMark V x) :
    sharpEMValidator.holds V.mem (push x (V.env w)) ↔ sharpEMCheck V x w := by
  rw [sharp_actual_em_validation]
  exact ⟨fun r => r.elim And.right (fun t => (t.1 h).elim),fun t => .inl ⟨h,t⟩⟩

theorem sharp_actual_em_validator_coded (h : ¬ sharpEMBoundedMark V x)
    (mark : Marked V α X R β f B T u x) (ok : sharpEMCheck V B w) :
    sharpEMValidator.holds V.mem (push x (V.env (V.ordered B w))) :=
  (sharp_actual_em_validation V x _).mpr (.inr ⟨h,B,w,rfl,sharp_actual_em_marked_codes mark,ok⟩)

end IU13B2.Dyadic.InternalTree.Loom
