import IU851LiftLaw
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge

/-- Remove the zero numerator and replace ordered pairs by the native
positive fraction codes. This construction also works in nonstandard omega. -/
def positivePart (M : Model.{u}) (A : M.obj) :=
  Cut M (PositiveQ M) (fun x => M.atPair A (qReadNum M x).v (qReadDen M x).v)

theorem positivePart_spec (A x : M.obj) :
    M.mem x (positivePart M A) ↔ M.mem x (PositiveQ M) ∧
      M.atPair A (qReadNum M x).v (qReadDen M x).v :=
  cut_spec _ (((numQReadNum (V.root M)).v.ord (numQReadDen (V.root M)).v).mem (V.const _)) _

theorem vPositivePart {Γ : Type u} {D : Ctx M Γ} {f : Γ → M.obj} (v : V D f) :
    V D (fun t => positivePart M (f t)) := by
  apply V.spec (r:=fun t A => ∀ x, M.mem x A ↔ M.mem x (PositiveQ M) ∧
    M.atPair (f t) (qReadNum M x).v (qReadDen M x).v)
  · apply IU823FO.D.all
    have x := V.last D.up
    exact (x.mem (V.last D).up).iff ((x.mem (V.const _)).and
      (((numQReadNum x).v.ord (numQReadDen x).v).mem v.up.up))
  intro t A
  exact ⟨fun e => M.ext _ _ fun x => (e x).trans (positivePart_spec _ _).symm,
    by rintro rfl;exact positivePart_spec _⟩

def posRatio (q : QPos M) := rat q.num q.den (nz q.den_pos)

theorem posRatio_lt (p q : QPos M) : posRatio p < posRatio q ↔ QLt p q :=
  rat_lt _ _ _ _ _ _

theorem posRatio_sum (p q r : QPos M) : posRatio p < posRatio q + posRatio r ↔
    QLt p (qAdd q r) := by
  rw [posRatio,posRatio,posRatio,rat_lt_add]
  unfold QLt qAdd
  apply iff_of_eq
  congr 1
  exact IU862.Native.Arithmetic.mul_comm _ _

theorem positive_higher {A : M.obj} (h : IU845.Good (basis M) A)
    {r : Rat845 M} (e : IU845.Has A r) :
    ∃ q : QPos M, IU845.Has A (posRatio q) ∧ r < posRatio q := by
  obtain ⟨s,b,l⟩ := h.round e
  obtain ⟨i,j,t,rfl⟩ := as_ratio s
  have k : 0 < i := by
    rcases zle i with u|u
    · subst i
      rw [rat,num_zero,Localization.mk_zero] at l
      exact (not_lt_of_ge (IU845.Fr.nn r) l).elim
    exact u
  exact ⟨⟨i,j,k,(zle j).resolve_left (Ne.symm t)⟩,b,l⟩

theorem portion {A : M.obj} (h : IU845.Good (basis M) A) (q : QPos M) :
    cutHas (positivePart M A) q ↔ IU845.Has A (posRatio q) := by
  rw [cutHas,positivePart_spec,and_iff_right (qCode_mem q)]
  change M.atPair A (qRead M (qCode q)).num.v (qRead M (qCode q)).den.v ↔ _
  rw [qRead_code]
  exact h.iff (rat_code _ _ _)

theorem positive_mem {A : M.obj} (h : IU845.Good (basis M) A) :
    M.mem (positivePart M A) (NumberCuts M) := by
  have sub (x : M.obj) (a : M.mem x (positivePart M A)) := ((positivePart_spec A x).mp a).1
  have e (x : M.obj) (a : M.mem x (PositiveQ M)) :
      M.mem x (positivePart M A) ↔ IU845.Has A (posRatio (qRead M x)) := by
    have t := portion h (qRead M x)
    rwa [cutHas,qCode_read a] at t
  refine (numerical_cut_spec _).mpr ⟨sub,?_,?_⟩
  · intro x y a b l
    have c := sub y b
    exact (e _ a).mpr (h.down ((e _ c).mp b)
      (le_of_lt ((posRatio_lt _ _).mpr ((fractionOrder_cmp_read a c).mp l))))
  intro x a
  have c := sub x a
  obtain ⟨q,b,l⟩ := positive_higher h ((e _ c).mp a)
  refine ⟨_,(portion h _).mpr b,?_⟩
  have t := (fractionOrder_cmp _ _).mpr ((posRatio_lt _ _).mp l)
  rwa [qCode_read c] at t

theorem portion_restore {A : M.obj} (h : IU845.Good (basis M) A) :
    liftCut M (positivePart M A) = A := by
  apply M.ext
  intro t
  by_cases f : IU845.Frac M.omega t
  · obtain ⟨i,j,rfl,l⟩ := frac_parts f
    refine (marked_iff (positive_mem h) i j).trans ((Iff.trans ?_ (h.iff (rat_code i j (nz l))).symm))
    constructor
    · rintro ⟨_,q,b,r⟩
      exact h.down ((portion h q).mp b)
        (le_of_lt ((rat_lt i j q.num q.den (nz l) (nz q.den_pos)).mpr r))
    intro b
    obtain ⟨q,u,v⟩ := positive_higher h b
    exact ⟨(zle j).resolve_left (Ne.symm (nz l)),q,(portion h q).mpr u,(rat_lt _ _ _ _ _ _).mp v⟩
  refine iff_of_false (fun a => ?_) (fun a => f (h.1 _ a))
  obtain ⟨x,y,hx,hy,rfl⟩ := (IU862.Native.prodObj_spec _ _ _).mp ((liftCut_spec _ _).mp a).1
  let i : N M := ⟨x,hx⟩
  let j : N M := ⟨y,hy⟩
  obtain ⟨l,q,b,r⟩ := (marked_iff (positive_mem h) i j).mp a
  have c := h.down ((portion h q).mp b) (le_of_lt ((rat_lt i j q.num q.den (nz l) (nz q.den_pos)).mpr r))
  exact f (h.1 _ ((h.iff (rat_code _ _ _)).mpr c))

end IU851.Join
