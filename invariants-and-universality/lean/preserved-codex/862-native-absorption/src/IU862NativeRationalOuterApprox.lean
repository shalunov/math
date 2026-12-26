import IU862NativeRationalCountableOpen

/-! A genuine single-epsilon approximation for the physical outer
candidate, using an Archimedean argument on the same internal omega. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 6200

local infixl:70 " *ₘ " => times
local infixl:65 " +ₘ " => plus

theorem cut_comparable {L R : M.obj} (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M)) :
    M.sub L R ∨ M.sub R L := by
  by_cases no : M.sub L R
  · exact .inl no
  apply Or.inr
  change ¬ ∀ x, M.mem x L → M.mem x R at no
  obtain ⟨x,h⟩ := not_forall.mp no
  have lx : M.mem x L := by
    by_cases h' : M.mem x L
    · exact h'
    · exact (h (fun y => (h' y).elim)).elim
  have rx : ¬ M.mem x R := fun x => h (fun _ => x)
  let a := qRead M x
  have qa := qCode_read (((numerical_cut_spec _).mp l).1 x lx)
  have aL : cutHas L a := by rwa [cutHas,qa]
  have aR : ¬ cutHas R a := by rwa [cutHas,qa]
  intro y hy
  let b := qRead M y
  have qb := qCode_read (((numerical_cut_spec _).mp r).1 y hy)
  have bR : cutHas R b := by rwa [cutHas,qb]
  have ba : QLt b a := (q_trichotomy b a).resolve_right (by
    rintro (e|g)
    · exact aR ((numerical_cut_congr r e).mp bR)
    · exact aR (numerical_cut_down r bR g))
  have z := numerical_cut_down l aL ba
  rwa [cutHas,qb] at z

def scaleBy (r : QPos M) (n : N M) : QPos M :=
  ⟨r.num *ₘ S n,r.den,mul_pos r.num_pos (llt (zle n) (next n)),r.den_pos⟩

theorem scale_zero (r : QPos M) : QEq (scaleBy r 0) r := by
  change r.num *ₘ 1 *ₘ r.den = r.num *ₘ r.den
  rw [mul_one]

theorem scale_succ (r : QPos M) (n : N M) : QEq (scaleBy r (S n)) (qAdd (scaleBy r n) r) := by
  change (r.num *ₘ S (S n)) *ₘ (r.den *ₘ r.den) =
    ((r.num *ₘ S n) *ₘ r.den +ₘ r.num *ₘ r.den) *ₘ r.den
  rw [← add_mul,mul_succ,mul_assoc]

theorem rationalCut_congr {a b : QPos M} (h : QEq a b) :
    RationalCut M a = RationalCut M b := by
  apply numerical_cut_ext (rationalCut_mem a) (rationalCut_mem b)
  intro r
  rw [rationalCut_has,rationalCut_has]
  exact qEq_lt_right h

variable {Γ : Type u} {C : Ctx M Γ}

theorem dScaleLt (r : QPos M) {x : Γ → M.obj} {n : Γ → N M}
    (dx : V C x) (dn : Num C n) :
    D C (fun t => QLt (qRead M (x t)) (scaleBy r (n t))) :=
  (numTimes (numQReadNum dx) (Num.const r.den)).lt
    (numTimes (numTimes (Num.const r.num) dn.s) (numQReadDen dx))

theorem vScaledCut (r : QPos M) {n : Γ → N M} (dn : Num C n) :
    V C (fun t => RationalCut M (scaleBy r (n t))) := by
  apply V.spec (r:=fun t L => ∀ x, M.mem x L ↔ M.mem x (PositiveQ M) ∧ QLt (qRead M x) (scaleBy r (n t)))
  · apply D.all
    let x := V.last C.up
    exact (x.mem (V.last C).up).iff ((x.mem (V.const _)).and (dScaleLt r x dn.up.up))
  · exact fun t L => ⟨fun h => M.ext _ _ fun x => (h x).trans (rationalCut_spec _ x).symm,
      by rintro rfl; exact rationalCut_spec _⟩

theorem scale_above_one (r : QPos M) : QLt (qOne M) (scaleBy r r.den) := by
  change (1 : N M) *ₘ r.den < (r.num *ₘ S r.den) *ₘ 1
  rw [one_mul,mul_one]
  have e := Sle.mpr r.num_pos
  have k : (1 : N M) *ₘ S r.den ≤ r.num *ₘ S r.den := by
    rcases e with h|h
    · exact .inl (congrArg (fun x => x *ₘ S r.den) h)
    · exact .inr (mul_strict_of_pos_right (llt (zle _) (next _)) h)
  rw [one_mul] at k
  exact tll (next _) k

theorem cut_not_absorb_positive {A : M.obj} (a : M.mem A (NumberCuts M))
    (bounded : M.sub A (CutOne M)) (p : QPos M) :
    ¬ M.sub (CutAdd M A (RationalCut M p)) A := by
  intro inc
  have init : M.sub (RationalCut M p) A := by
    intro x hx
    have q := qCode_read (((numerical_cut_spec _).mp (rationalCut_mem p)).1 _ hx)
    exact inc x (by
      rw [← q] at hx ⊢
      exact (cutAdd_has a (rationalCut_mem _) _).mpr (.inr (.inl hx)))
  have all (n : N M) : M.sub (RationalCut M (scaleBy p n)) A := by
    apply D.ind (r:=fun n => M.sub (RationalCut M (scaleBy p n)) A) _ _ _ n
    · exact dSub (vScaledCut p (Num.norm (V.root M))) (V.const A)
    · rwa [rationalCut_congr (scale_zero p)]
    · intro k ih
      rw [rationalCut_congr (scale_succ p k),← cut_add_rational]
      exact fun x hx => inc x (cut_add_mono (rationalCut_mem _) (rationalCut_mem _) a
        (rationalCut_mem _) ih (fun _ h => h) x hx)
  have v := (rationalCut_has _ _).mpr (scale_above_one p)
  exact qLt_irrefl _ ((rationalCut_has (qOne M) _).mp (bounded _ (all p.den _ v)))

theorem outer_candidate_bounded {v E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : M.sub E (IU882.C M)) : M.sub (OuterCandidate M v E) (CutOne M) := by
  have k := outer_directed_lower w.1 ⟨⟨fun _ h => h,tapeLocal_open (clopen_full M).2.choose_spec⟩,e⟩
  rwa [numeric_open_clopen w (clopen_full M),w.2.2.1] at k

theorem outer_approach_open {v E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : M.sub E (IU882.C M)) (ε : QPos M) :
    ∃ U, OpenAbove M E U ∧ M.sub (CanonicalOpenMass M v U)
      (CutAdd M (OuterCandidate M v E) (RationalCut M ε)) := by
  apply Classical.byContradiction
  intro no
  have a := outer_candidate_mem v E
  have bound : ∀ U, OpenAbove M E U → M.sub (CutAdd M (OuterCandidate M v E) (RationalCut M ε))
      (CanonicalOpenMass M v U) := by
    intro U cu
    exact (cut_comparable (numeric_open_mem (E:=U) w.1) (cutAdd_mem a (rationalCut_mem ε))).resolve_left
      (fun h => no ⟨U,cu,h⟩)
  exact cut_not_absorb_positive a (outer_candidate_bounded w e) ε
    (outer_directed_greatest (cutAdd_mem a (rationalCut_mem ε)) bound)

end IU862.Native.Arithmetic
end
