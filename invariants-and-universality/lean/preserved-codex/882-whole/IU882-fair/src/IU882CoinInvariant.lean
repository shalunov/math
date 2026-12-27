import IU882CoinCompleted
import IU882CoinDecision
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
local infixl:70 " *ₘ " => times
variable {μ : M.obj}

/-- Internal lower and upper Borel brackets, with an identical actual
value of the same graph on both brackets. -/
def Completed (μ : M.obj) (P : Real M → Prop) (v : M.obj) :=
  ∃ L U, M.mem L (ActualBorel M) ∧ M.mem U (ActualBorel M) ∧
    (∀ x : Real M, M.mem x.v L → P x) ∧ (∀ x : Real M, P x → M.mem x.v U) ∧
    read M μ L = v ∧ read M μ U = v

theorem completed_unique (l : NativeFair M μ) {v w : M.obj}
    (p : Completed μ P v) (q : Completed μ P w) : v = w := by
  have le {a b} (h : Completed μ P a) (j : Completed μ P b) : M.sub a b := by
    obtain ⟨L,_,u,_,s,_,rfl,_⟩ := h
    obtain ⟨_,U,_,t,_,f,_,rfl⟩ := j
    apply probability_mono l.1 u t
    intro x v
    obtain ⟨y,rfl⟩ := (C_spec _).mp (((actualBorel_spec _).mp u).1 _ v)
    exact f y (s _ v)
  exact M.ext _ _ fun x => ⟨le p q x,le q p x⟩

theorem completed_zero (l : NativeFair M μ) (p : BorelNull μ P) :
    Completed μ P M.empty := by
  obtain ⟨Z,h,e,b⟩ := p
  exact ⟨M.empty,Z,borel_empty M,h,fun _ a => (M.empty_spec _ a).elim,b,l.1.2.1,e⟩

theorem completed_full (l : NativeFair M μ) (p : BorelNull μ (fun x => ¬P x)) :
    Completed μ P (CutOne M) := by
  obtain ⟨Z,h,e,b⟩ := p
  have a := (actualBorel_sigma M).2.2.1 _ h
  have u := probability_complement_sum l.1 h
  rw [e,cutAdd_comm (numerical_zero M) (l.1.1.2 _ a),cut_add_zero (l.1.1.2 _ a)] at u
  exact ⟨_,_,a,(actualBorel_sigma M).2.1,fun x t => byContradiction fun v =>
    ((clopenDiff_spec _ _ _).mp t).2 (b x v),fun x _ => (C_spec _).mpr ⟨x,rfl⟩,u,l.1.2.2.1⟩

theorem remove_zero (l : NativeFair M μ) {T Z : M.obj}
    (a : M.mem T (ActualBorel M)) (b : M.mem Z (ActualBorel M)) (h : read M μ Z = M.empty) :
    read M μ (ClopenDiff M T Z) = read M μ T := by
  let E := ClopenDiff M T Z
  let F := ClopenDiff M T E
  have e := borel_diff_two a b
  have f := borel_diff_two a e
  have u : TapeUnion M E F = T := by
    apply M.ext; intro x
    rw [tapeUnion_spec]
    exact ⟨fun t => t.elim (fun t => ((clopenDiff_spec _ _ _).mp t).1)
      (fun t => ((clopenDiff_spec _ _ _).mp t).1),
      fun t => if p : M.mem x E then .inl p else .inr ((clopenDiff_spec _ _ _).mpr ⟨t,p⟩)⟩
  have s := probability_mono l.1 f b (by
    intro x y
    obtain ⟨r,t⟩ := (clopenDiff_spec _ _ _).mp y
    exact byContradiction fun v => t ((clopenDiff_spec _ _ _).mpr ⟨r,v⟩))
  rw [h] at s
  have q : read M μ F = M.empty := M.ext _ _ fun x => ⟨s _,fun t => (M.empty_spec _ t).elim⟩
  have y := probability_add_two l.1 e f (fun _ t => ((clopenDiff_spec _ _ _).mp t.2).2 t.1)
  rw [u,q,cut_add_zero (l.1.1.2 _ e)] at y
  exact y.symm

/-- A completed invariant event is independent of every actual Borel
test. Its actual cut is idempotent. The prefix-exchange proof of the
dichotomy works directly with finite budget inequalities. -/
theorem invariant_borel (ad : AD M) (l : NativeFair M μ) (d : Region M P) (p : Stable P) :
    ∃ v, Completed μ P v ∧ CutMul M v v = v ∧
      (v = M.empty ∨ v = CutOne M) ∧
      ∀ T, M.mem T (ActualBorel M) →
        Completed μ (fun x => P x ∧ M.mem x.v T) (CutMul M v (read M μ T)) := by
  rcases decide ad d p with h|h
  · obtain ⟨Z,z,e,b⟩ := to_borel ad l d h
    refine ⟨_,completed_zero l ⟨Z,z,e,b⟩,cut_mul_zero (numerical_zero M),.inl rfl,
      fun T t => ?_⟩
    rw [cutMul_comm (numerical_zero M) (l.1.1.2 _ t),cut_mul_zero (l.1.1.2 _ t)]
    exact completed_zero l ⟨Z,z,e,fun x a => b x a.1⟩
  obtain ⟨Z,z,e,b⟩ := to_borel ad l (fun a => (d a).neg) h
  refine ⟨_,completed_full l ⟨Z,z,e,b⟩,cut_mul_one (cutOne_mem M),.inr rfl,fun T t => ?_⟩
  rw [cutMul_comm (cutOne_mem M) (l.1.1.2 _ t),cut_mul_one (l.1.1.2 _ t)]
  refine ⟨_,T,borel_diff_two t z,t,fun x a => ?_,fun _ a => a.2,remove_zero l t z e,rfl⟩
  obtain ⟨r,q⟩ := (clopenDiff_spec _ _ _).mp a
  exact ⟨byContradiction fun v => q (b x v),r⟩

theorem equal_prefix_mass (ad : AD M) (l : NativeFair M μ) (d : Region M P) (p : Stable P)
    (n : N M) (x y : Real M) : ∃ v,
    Completed μ (fun z => P z ∧ Agree x z n) v ∧
    Completed μ (fun z => P z ∧ Agree y z n) v := by
  obtain ⟨v,_,_,_,u⟩ := invariant_borel ad l d p
  have e (a z : Real M) : M.mem z.v (TapeCylinder M n a) ↔ Agree a z n := by
    rw [tapeCylinder_spec,view_eq,and_iff_right ((C_spec _).mpr ⟨z,rfl⟩)]
    exact Iff.rfl
  have c (a : Real M) : Completed μ (fun z => P z ∧ Agree a z n) (CutMul M v (weight 1 n)) := by
    have t := u _ (native_borel_cylinder n a)
    simp only [e,fair_weight l] at t
    exact t
  exact ⟨_,c x,c y⟩

theorem no_undecided (ad : AD M) (l : NativeFair M μ) : ¬Fair.Undecided M := by
  rintro ⟨A,_,p,q⟩
  have d : Region M (fun x => M.mem (cls x) A) := fun a => (vCls a).mem (V.const _)
  have r : Stable (fun x => M.mem (cls x) A) := fun x y h => by
    dsimp only; rw [(cls_eq _ _).mpr h]; exact id
  obtain ⟨v,⟨L,U,a,b,s,t,i,j⟩,_,e,_⟩ := invariant_borel ad l d r
  rcases e with rfl|rfl
  · apply q
    apply (conull _).mpr
    exact (from_borel ad l d ⟨U,b,j,t⟩).sub fun x u => byContradiction fun w =>
      u ((diff_spec _ _ _).mpr ⟨(q_spec _).mpr ⟨_,rfl⟩,w⟩)
  apply p
  apply (conull_iff ad l d).mpr
  have u := probability_complement_sum l.1 a
  let F := ClopenDiff M (C M) L
  have h := (actualBorel_sigma M).2.2.1 _ a
  have z : M.sub (read M μ F) M.empty := by
    rw [i,cutAdd_comm (cutOne_mem M) (l.1.1.2 _ h)] at u
    apply bounded_cut_cancel _ _ (CutOne M) (l.1.1.2 _ h) (numerical_zero M) (cutOne_mem M)
      (probability_cut_bounded l.1 h) (fun _ e => (M.empty_spec _ e).elim) (fun _ => id)
    rw [u,cutAdd_comm (numerical_zero M) (cutOne_mem M),cut_add_zero (cutOne_mem M)]
    exact fun _ => id
  exact ⟨F,h,M.ext _ _ fun x => ⟨z _,fun k => (M.empty_spec _ k).elim⟩,fun x k =>
    (clopenDiff_spec _ _ _).mpr ⟨(C_spec _).mpr ⟨x,rfl⟩,fun w => k (s x w)⟩⟩
end IU882.Coin
