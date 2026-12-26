import IU862NativeTensorRecursion
import IU862NativeGoodPrefixes

/-! Prefix consistency and the coherent coded finite ordered tensor tower
on every internally finite length, with the original factors. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 6500000
set_option maxRecDepth 7000

def TensorRestricts (M : Model.{u}) (W : M.obj) (i j : N M) :=
  ∀ E, M.sub E (Arrays M i.v) →
    (M.mem E (TensorState M W i) ↔
      Big M (TensorState M W j) (fun p => M.mem (Restrict M i.v p) E))

theorem dTensorRestricts (W : M.obj) {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    D A (fun t => TensorRestricts M W (i t) (j t)) := by
  unfold TensorRestricts
  apply D.all
  let E := V.last A
  refine (dSub E (vArrays di.up.v)).imp ((E.mem (vTensorState W di.up)).iff ?_)
  apply dBigVar (vTensorState W dj.up)
  exact (vRestrict di.up.up.v (V.last A.up)).mem E.up

theorem restrict_array_self {I p : M.obj} (h : M.mem p (Arrays M I)) :
    Restrict M I p = p := by
  have g := (arrays_spec _ _).mp h
  exact M.ext _ _ (fun x => (restrict_graph I p x).trans (g.1 x).symm)

theorem tensorRestricts_self (W : M.obj) {i : N M}
    (u : Ultra M (Arrays M i.v) (TensorState M W i)) : TensorRestricts M W i i := by
  intro E e
  refine (u.big_iff e).symm.trans ?_
  exact big_congr u (fun p hp => by rw [restrict_array_self hp])

theorem tensorRestricts_step (W : M.obj) (w : ∀ n : N M, Ultra M (Deg M) (read M W n.v))
    {i j : N M} (le : i ≤ j) (old : TensorRestricts M W i j) : TensorRestricts M W i (S j) := by
  intro E e
  have u := tensorState_ultra W w j
  have q := tensorState_ultra W w (S j)
  have tst := extended_test u (w j) q (tensorState_extends W w j)
    ((vRestrict (V.const i.v) (V.root M)).mem (V.const E))
  refine (old E e).trans (Iff.symm (tst.trans ?_))
  apply big_congr u
  intro p hp
  have localEq (y : M.obj) : Restrict M i.v (Append M j p y) = Restrict M i.v p := by
    rw [← restrict_restrict (Append M j p y) (nat_sub_of_le le),restrict_append_lower j hp]
  refine (big_congr (w j) (fun y _ => by rw [localEq y])).trans ?_
  exact ⟨fun a => ((w j).witness a).choose_spec.2,fun a => (w j).all (fun _ _ => a)⟩

theorem tensorRestricts_all (W : M.obj) (w : ∀ n : N M, Ultra M (Deg M) (read M W n.v))
    (i j : N M) (h : i ≤ j) : TensorRestricts M W i j := by
  apply D.ind (r:=fun j : N M => ∀ i : N M, i ≤ j → TensorRestricts M W i j) _ _ _ j i h
  · apply D.allN
    let i := Num.norm (V.last (base M))
    let j := (Num.norm (V.root M)).up
    exact (i.le j).imp (dTensorRestricts W i j)
  · intro i h
    rcases h with e|l
    · subst i
      exact tensorRestricts_self W (tensorState_ultra W w 0)
    · exact (lt0 i l).elim
  · intro j ih i h
    rcases h with e|l
    · subst i
      exact tensorRestricts_self W (tensorState_ultra W w (S j))
    · have h' : i ≤ j := (ltS.mp l).elim Or.inl Or.inr
      exact tensorRestricts_step W w h' (ih i h')

theorem tensorState_push (W : M.obj) (w : ∀ n : N M, Ultra M (Deg M) (read M W n.v))
    {i j : N M} (h : i ≤ j) :
    Pushes M (Arrays M j.v) (TensorState M W j) (Arrays M i.v) (TensorState M W i)
      (PrefixRestriction M i.v j.v) := by
  intro E e
  have u := tensorState_ultra W w j
  have p := prefixRestriction_map (nat_sub_of_le h)
  refine (tensorRestricts_all W w i j h E e).trans ?_
  exact (big_congr u (fun x hx => by rw [p.2 x hx])).trans (push_inv_big u p.1).symm

def FiniteTensorRoster (M : Model.{u}) (Q W : M.obj) :=
  Maps M M.omega (TensorLawSpace M) Q ∧
    Maps M M.omega (M.power (M.power (Deg M))) W ∧
    (∀ n : N M, Ultra M (Arrays M n.v) (read M Q n.v)) ∧
    (∀ n : N M, Ultra M (Deg M) (read M W n.v)) ∧
    (∀ n : N M, ExtendLaw M n (read M Q n.v) (read M W n.v) (read M Q (S n).v)) ∧
    ∀ i j : N M, i ≤ j →
      Pushes M (Arrays M j.v) (read M Q j.v) (Arrays M i.v) (read M Q i.v)
        (PrefixRestriction M i.v j.v)

theorem actual_finite_tensor_roster (W : M.obj)
    (graph : Maps M M.omega (M.power (M.power (Deg M))) W)
    (w : ∀ n : N M, Ultra M (Deg M) (read M W n.v)) :
    ∃ Q, FiniteTensorRoster M Q W := by
  refine ⟨TensorRoster M W,tensorRoster_maps W,graph,?_,w,?_,?_⟩
  · intro n
    rw [tensorRoster_read W n]
    exact tensorState_ultra W w n
  · intro n
    rw [tensorRoster_read W n,tensorRoster_read W (S n)]
    exact tensorState_extends W w n
  · intro i j h
    rw [tensorRoster_read W i,tensorRoster_read W j]
    exact tensorState_push W w h

end IU862.Native.Iteration
