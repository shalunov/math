import FirstJump.Minima
import FirstJump.Assemble

/-! Compare the two lexicographic presentations, turn dyadic names into
the signed rational representation, and apply the original minima package. -/
open Set MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR (Cone At)
open FirstJump.Attainment FirstJump.Recovery
noncomputable section
namespace FirstJump
set_option maxHeartbeats 1300000
variable {x y m : Tape} {H : ActualDegrees → ActualDegrees}

theorem of_dyadic (h : Minima.LeftCE x m) : LeftCE x m := by
  obtain ⟨a,b,u,v,_,p,g,t⟩ := h.rationals
  have e : rational a (fun _ => 0) (Nat.pred ∘ b) =
      fun i => (((a i : ℚ) / b i : ℚ) : ℝ) := by
    funext i
    have eq : ((b i).pred : ℝ) + 1 = (b i : ℝ) := by
      exact_mod_cast Nat.succ_pred_eq_of_pos (p i)
    simp only [rational,Function.comp_apply,Nat.cast_zero,sub_zero,eq,Rat.cast_div,Rat.cast_natCast]
  refine ⟨a,fun _ => 0,Nat.pred ∘ b,u,.const 0,.comp .pred v,?_⟩
  rw [e]
  exact ⟨fun _ _ l => Rat.cast_le.mpr (g l),t⟩

theorem of_common_test (h : Minima.CommonTest x y) : Tested x y := by
  obtain ⟨z,r,l,V,W,⟨a,u,p⟩,⟨b,v,q⟩,e⟩ := h
  refine ⟨z,r,of_dyadic l,a,b,u,v,fun n => ?_⟩
  rw [← p,← q]
  exact e n

theorem shared_to_nonbase (h : Cofinal (At H Shared)) : Cofinal (At H Nonbase) :=
  Minima.degree_ii_to_iii h

theorem nonbase_to_tested (d : Cone (At H ActualTuringLe)) (h : Cofinal (At H Nonbase)) :
    Cofinal (At H Tested) := by
  intro b
  obtain ⟨x,v,y,e,u⟩ := Minima.degree_iii_to_iv d h b
  exact ⟨x,v,y,e,of_common_test u⟩

theorem lex_of_toLex (h : toLex x ≤ toLex y) : Minima.LexLE x y := by
  intro n e
  by_contra! l
  exact (not_lt_of_ge h) (show toLex y < toLex x from ⟨n,fun i hi => (e i hi).symm,l⟩)

theorem complete_minima (x : Tape) : CompleteMinima x := by
  rintro S z ⟨m,b⟩ ⟨a,u,e⟩ r
  exact Minima.RandomMinimum.jump_le
    ⟨r,S,⟨a,u,e.symm⟩,m,fun w hw => lex_of_toLex (b w hw)⟩

theorem swap : SwapRandomness :=
  fun _ _ _ u v => Minima.vanLambalgen_rev.mp (Minima.vanLambalgen.mpr ⟨u,v⟩)

/-- §6 with all random minimum and transformed section proofs instantiated. -/
theorem recover_cone (D : Selection H) (S : Coding.Schedule) (L : Limits D S)
    (adjoin : Adjoins H) (dom : Cone (At H ActualTuringLe)) : Cone (At H AboveJump) :=
  jump_cone D S L swap complete_minima adjoin dom

end FirstJump
