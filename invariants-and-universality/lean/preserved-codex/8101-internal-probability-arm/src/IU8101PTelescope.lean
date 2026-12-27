import IU8101PChoose
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

def reserve (i : N M) : QPos M := ⟨1,S i,next 0,ltS.mpr (zle _)⟩

theorem reserve_less (i : N M) : QLt (reserve (S i)) (reserve i) := by
  change times 1 (S i) < times 1 (S (S i))
  rw [one_mul,one_mul]
  exact next _

def errorQ (i : N M) := qSub (reserve i) (reserve (S i)) (reserve_less i)

theorem error_lt (i : N M) : QLt (errorQ i) (qOne M) := by
  have t : QLt (errorQ i) (reserve i) :=
    (qEq_lt_right (q_sub_add _ _ (reserve_less i))).mp (q_lt_add_left _ _)
  by_contra no
  apply absurd (qLt_left_of_not_lt no t)
  change ¬ times 1 (S i) < times 1 1
  rw [one_mul,mul_one]
  exact nlt (Sle.mpr (ltS.mpr (zle _)))

def successQ (i : N M) := qSub (qOne M) (errorQ i) (error_lt i)

theorem reserve_eq (i : N M) :
    CutAdd M (RationalCut M (reserve (S i))) (RationalCut M (errorQ i)) =
    RationalCut M (reserve i) := by
  rw [cutAdd_comm (rationalCut_mem _) (rationalCut_mem _),cut_add_rational]
  exact rationalCut_congr (q_sub_add _ _ _)

theorem total_weight (i : N M) :
    CutAdd M (RationalCut M (successQ i)) (RationalCut M (errorQ i)) = CutOne M := by
  rw [cut_add_rational]
  exact rationalCut_congr (q_sub_add _ _ _)

theorem rational_positive (r : QPos M) : PositiveCut M (RationalCut M r) :=
  ⟨_,(rationalCut_has r (qHalf r)).mpr (q_half_lt r)⟩

theorem reserve_vanish (x : M.obj) : ¬ ∀ i : N M, M.mem x (RationalCut M (reserve i)) := by
  intro h
  let q := qRead M x
  have l := ((rationalCut_spec _ _).mp (h q.den)).2
  change times q.num (S q.den) < times 1 q.den at l
  rw [one_mul] at l
  have d : times 1 (S q.den) ≤ times q.num (S q.den) := by
    rcases (show (1 : N M) ≤ q.num from Sle.mpr q.num_pos) with e|t
    · rw [e];exact .inl rfl
    exact .inr (mul_strict_of_pos_right (ltS.mpr (zle _)) t)
  rw [one_mul] at d
  exact ir _ (trans (next q.den) (llt d l))

theorem vFraction {q : Γ → QPos M} (a : Num A (fun t => (q t).num))
    (b : Num A (fun t => (q t).den)) : V A (fun t => RationalCut M (q t)) := by
  have v : V A (fun t => qCode (q t)) := (a.cp b).v
  simpa only [qRead_code] using vRationalCutRead v

theorem vReserve {i : Γ → N M} (n : Num A i) :
    V A (fun t => RationalCut M (reserve (i t))) := vFraction (Num.const _) n.s

theorem vError {i : Γ → N M} (n : Num A i) :
    V A (fun t => RationalCut M (errorQ (i t))) :=
  vFraction ((numTimes (Num.const _) n.s.s).cut (numTimes (Num.const _) n.s)) (numTimes n.s n.s.s)

theorem vSuccess {i : Γ → N M} (n : Num A i) :
    V A (fun t => RationalCut M (successQ (i t))) :=
  let b := numTimes n.s n.s.s
  let a := (numTimes (Num.const (1 : N M)) n.s.s).cut (numTimes (Num.const (1 : N M)) n.s)
  vFraction ((numTimes (Num.const _) b).cut (numTimes a (Num.const _))) (numTimes (Num.const _) b)

end IU8101.FO.Probability
