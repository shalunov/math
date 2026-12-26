import IU862NativeRationalCodedOpen

/-! An exact summable epsilon schedule on the model's own omega.
Countable addition is the physical union of the finite partial sums. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 6600

local infixl:70 " *ₘ " => times
local infixl:65 " +ₘ " => plus

def Rem (ε : QPos M) (n : N M) : QPos M :=
  ⟨ε.num,ε.den *ₘ IU821FO.pow n,ε.num_pos,mul_pos ε.den_pos (IU821FO.pow_pos n)⟩

theorem rem_zero (ε : QPos M) : QEq (Rem ε 0) ε := by
  change ε.num *ₘ ε.den = ε.num *ₘ (ε.den *ₘ IU821FO.stretch 1 0)
  rw [IU821FO.stretch_zero,mul_one]

theorem rem_den_succ (ε : QPos M) (n : N M) :
    (Rem ε (S n)).den = (Rem ε n).den +ₘ (Rem ε n).den := by
  change ε.den *ₘ IU821FO.stretch 1 (S n) =
    ε.den *ₘ IU821FO.stretch 1 n +ₘ ε.den *ₘ IU821FO.stretch 1 n
  rw [IU821FO.stretch_s,mul_add]

theorem rem_split (ε : QPos M) (n : N M) :
    QEq (qAdd (Rem ε (S n)) (Rem ε (S n))) (Rem ε n) := by
  change (ε.num *ₘ (Rem ε (S n)).den +ₘ ε.num *ₘ (Rem ε (S n)).den) *ₘ (Rem ε n).den =
    ε.num *ₘ ((Rem ε (S n)).den *ₘ (Rem ε (S n)).den)
  rw [add_mul,← mul_add,← rem_den_succ,mul_assoc]

theorem rem_cut_split (ε : QPos M) (n : N M) :
    CutAdd M (RationalCut M (Rem ε (S n))) (RationalCut M (Rem ε (S n))) =
      RationalCut M (Rem ε n) :=
  (cut_add_rational _ _).trans (rationalCut_congr (rem_split ε n))

variable {Γ : Type u} {C : Ctx M Γ}

theorem numRemDen (ε : QPos M) {n : Γ → N M} (dn : Num C n) :
    Num C (fun t => (Rem ε (n t)).den) := numTimes (Num.const ε.den) (IU821FO.stretchD (Num.const 1) dn)

theorem vRemCode (ε : QPos M) {n : Γ → N M} (dn : Num C n) :
    V C (fun t => qCode (Rem ε (n t))) := ((Num.const ε.num).cp (numRemDen ε dn)).v

theorem vRemCut (ε : QPos M) {n : Γ → N M} (dn : Num C n) :
    V C (fun t => RationalCut M (Rem ε (n t))) := by
  have h := vRationalCutRead (vRemCode ε dn)
  unfold V at h ⊢
  exact h.congr (fun _ => by simp only [qRead_code])

def SlackCodes (M : Model.{u}) (ε : QPos M) :=
  InternalGraph M M.omega (fun i => qCode (Rem ε (S (asN M i))))

theorem slackCodes_read (ε : QPos M) (i : N M) :
    read M (SlackCodes M ε) i.v = qCode (Rem ε (S i)) := by
  have g : GraphOn M M.omega (SlackCodes M ε) (fun j => qCode (Rem ε (S (asN M j)))) :=
    internal_graph_spec (vRemCode ε (Num.norm (V.root M)).s)
  rw [at_read g i.ok,asN_v]

def OuterMassBank (M : Model.{u}) (v E : M.obj) :=
  InternalGraph M M.omega (fun i => OuterCandidate M v (read M E i))

theorem outerMassBank_graph (v E : M.obj) :
    GraphOn M M.omega (OuterMassBank M v E) (fun i => OuterCandidate M v (read M E i)) :=
  internal_graph_spec (vOuterCandidate (V.const v) ((V.const E).rd (V.root M)))

theorem outerMassBank_read (v E : M.obj) (n : N M) :
    read M (OuterMassBank M v E) n.v = OuterCandidate M v (read M E n.v) :=
  at_read (outerMassBank_graph v E) n.ok

theorem outerMassBank_maps (v E : M.obj) : Maps M M.omega (NumberCuts M) (OuterMassBank M v E) :=
  maps_of_graph (outerMassBank_graph _ _) (fun _ _ => outer_candidate_mem v _)

def OpenSlack (M : Model.{u}) (v E U : M.obj) (ε : QPos M) :=
  ∀ n : N M, OpenAbove M (read M E n.v) (read M U n.v) ∧
    M.sub (CanonicalOpenMass M v (read M U n.v))
      (CutAdd M (OuterCandidate M v (read M E n.v)) (RationalCut M (Rem ε (S n))))

theorem find_openSlack (ad : AD M) {v E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (p : Maps M M.omega (M.power (IU882.C M)) E) (ε : QPos M) : ∃ U, OpenSlack M v E U ε := by
  obtain ⟨U,h⟩ := coded_open_approximants ad (H:=SlackCodes M ε) w p
  refine ⟨U,fun i => ?_⟩
  simpa only [slackCodes_read,qRead_code] using h i

theorem cut_add_rotate {A B C : M.obj} (a : M.mem A (NumberCuts M))
    (b : M.mem B (NumberCuts M)) (c : M.mem C (NumberCuts M)) :
    CutAdd M (CutAdd M A B) C = CutAdd M (CutAdd M A C) B := by
  rw [cut_add_assoc a b c,cutAdd_comm b c,← cut_add_assoc a c b]

theorem sumWithResidual {v E U : M.obj}
    (w : Maps M (ClopenSpace M) (NumberCuts M) v)
    {ε : QPos M} (h : OpenSlack M v E U ε) (n : N M) :
    M.sub (CutAdd M (SumTo M (OpenMassBank M v U) n) (RationalCut M (Rem ε n)))
      (CutAdd M (SumTo M (OuterMassBank M v E) n) (RationalCut M ε)) := by
  let P := OpenMassBank M v U
  let Q := OuterMassBank M v E
  have p : Maps M M.omega (NumberCuts M) P := openMassBank_maps w
  have q : Maps M M.omega (NumberCuts M) Q := outerMassBank_maps _ _
  change M.sub (CutAdd M (SumTo M P n) (RationalCut M (Rem ε n))) (CutAdd M (SumTo M Q n) (RationalCut M ε))
  apply D.ind (r:=fun i => M.sub (CutAdd M (SumTo M P i) (RationalCut M (Rem ε i)))
      (CutAdd M (SumTo M Q i) (RationalCut M ε))) _ _ _ n
  · let i := Num.norm (V.root M)
    exact dSub (vCutOp false (vSumTo (V.const P) i) (vRemCut ε i))
      (vCutOp false (vSumTo (V.const Q) i) (V.const _))
  · rw [sumTo_zero p,sumTo_zero q,rationalCut_congr (rem_zero ε)]
    exact fun _ z => z
  · intro i ih
    let p₀ := SumTo M P i
    let q₀ := SumTo M Q i
    let p₁ := read M P i.v
    let q₁ := read M Q i.v
    let r₁ := RationalCut M (Rem ε (S i))
    let r₀ := RationalCut M (Rem ε i)
    let R := RationalCut M ε
    have mp₀ := sumTo_mem p i
    have mq₀ := sumTo_mem q i
    have mp₁ := p.2 _ i.ok
    have mq₁ := q.2 _ i.ok
    have mr₁ := rationalCut_mem (Rem ε (S i))
    have mr₀ := rationalCut_mem (Rem ε i)
    have mR := rationalCut_mem ε
    have step : M.sub p₁ (CutAdd M q₁ r₁) := by
      change M.sub (read M (OpenMassBank M v U) i.v)
        (CutAdd M (read M (OuterMassBank M v E) i.v) r₁)
      rw [openMassBank_read,outerMassBank_read]
      exact (h i).2
    have l : M.sub (CutAdd M (CutAdd M p₀ p₁) r₁)
        (CutAdd M (CutAdd M p₀ (CutAdd M q₁ r₁)) r₁) :=
      cut_add_mono (cutAdd_mem mp₀ mp₁) mr₁ (cutAdd_mem mp₀ (cutAdd_mem mq₁ mr₁)) mr₁
        (cut_add_mono mp₀ mp₁ mp₀ (cutAdd_mem mq₁ mr₁) (fun _ h => h) step) (fun _ h => h)
    have swap : CutAdd M (CutAdd M p₀ (CutAdd M q₁ r₁)) r₁ =
        CutAdd M (CutAdd M p₀ r₀) q₁ := by
      rw [cut_add_assoc mp₀ (cutAdd_mem mq₁ mr₁) mr₁,cut_add_assoc mq₁ mr₁ mr₁,
        rem_cut_split ε i,cutAdd_comm mq₁ mr₀,← cut_add_assoc mp₀ mr₀ mq₁]
    rw [swap] at l
    rw [sumTo_succ p,sumTo_succ q,cut_add_rotate mq₀ mq₁ mR]
    exact fun x hx => cut_add_mono (cutAdd_mem mp₀ mr₀) mq₁ (cutAdd_mem mq₀ mR) mq₁
      ih (fun _ h => h) x (l x hx)

theorem openSlack_sum_bound {v E U : M.obj}
    (w : Maps M (ClopenSpace M) (NumberCuts M) v)
    {ε : QPos M} (h : OpenSlack M v E U ε) :
    M.sub (CountableCutSum M (OpenMassBank M v U))
      (CutAdd M (CountableCutSum M (OuterMassBank M v E)) (RationalCut M ε)) := by
  intro x hx
  let P := OpenMassBank M v U
  let Q := OuterMassBank M v E
  have p := openMassBank_maps (G:=U) w
  have q := outerMassBank_maps v E
  obtain ⟨n,hx⟩ := (countableCutSum_has P x).mp hx
  have a := sumTo_mem p n
  have b := sumTo_mem q n
  have z := sumWithResidual w h n x (cut_add_increasing a (rationalCut_mem _) x hx)
  exact cut_add_mono b (rationalCut_mem _) (countableCutSum_mem q) (rationalCut_mem _)
    (fun y d => (countableCutSum_has Q y).mpr ⟨n,d⟩) (fun _ d => d) x z

end IU862.Native.Arithmetic
end
