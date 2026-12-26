import IU862NativeIterationMarginal

/-! Canonical one-step ordered tensor extension for an arbitrary coded
roster of ultrafilters on the same internal Turing-degree carrier. -/

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500

def TensorNext (M : Model.{u}) (W : M.obj) (n : N M) (Q : M.obj) :=
  collect M fun S => M.sub S (Arrays M (IU823FO.S n).v) ∧
    Big M Q (fun b => Big M (read M W n.v) (fun y => M.mem (Append M n b y) S))

theorem dTensorNextTest (W : M.obj) {n : Γ → N M} {Q E : Γ → M.obj}
    (dn : Num A n) (dQ : V A Q) (dE : V A E) :
    D A (fun t => M.sub (E t) (Arrays M (S (n t)).v) ∧
      Big M (Q t) (fun b => Big M (read M W (n t).v) (fun y => M.mem (Append M (n t) b y) (E t)))) := by
  refine (dSub dE (vArrays dn.s.v)).and ?_
  apply dBigVar dQ
  apply dBigVar ((V.const W).rd dn.up.v)
  exact (vAppend dn.up.up (V.last A).up (V.last A.up)).mem dE.up.up

theorem tensorNext_spec (W : M.obj) (n : N M) (Q E : M.obj) :
    M.mem E (TensorNext M W n Q) ↔
    M.sub E (Arrays M (S n).v) ∧
      Big M Q (fun b => Big M (read M W n.v) (fun y => M.mem (Append M n b y) E)) := by
  apply collect_spec
  obtain ⟨g,h⟩ := sep (M.power (Arrays M (S n).v))
    (dTensorNextTest W (Num.const n) (V.const Q) (V.root M))
  exact ⟨g,fun z => (h z).trans ⟨And.right,fun q => ⟨(M.power_spec _ _).mpr q.1,q⟩⟩⟩

theorem vTensorNext (W : M.obj) {n : Γ → N M} {Q : Γ → M.obj}
    (dn : Num A n) (dQ : V A Q) : V A (fun t => TensorNext M W (n t) (Q t)) := by
  apply V.spec (r:=fun t u => ∀ E, M.mem E u ↔ M.sub E (Arrays M (S (n t)).v) ∧
    Big M (Q t) (fun b => Big M (read M W (n t).v) (fun y => M.mem (Append M (n t) b y) E)))
  · apply D.all
    exact ((V.last A.up).mem (V.last A).up).iff (dTensorNextTest W dn.up.up dQ.up.up (V.last A.up))
  · exact fun t u => ⟨fun h => M.ext _ _ fun z => (h z).trans (tensorNext_spec W _ _ _).symm,
      by rintro rfl; exact fun _ => tensorNext_spec W _ _ _⟩

theorem tensorNext_eq_of_extend (W : M.obj) {Q Q' : M.obj} {n : N M}
    (q : Ultra M (Arrays M n.v) Q) (w : Ultra M (Deg M) (read M W n.v))
    (q' : Ultra M (Arrays M (S n).v) Q') (e : ExtendLaw M n Q (read M W n.v) Q') :
    Q' = TensorNext M W n Q := by
  apply M.ext
  intro E
  rw [tensorNext_spec]
  have spec (d : M.sub E (Arrays M (S n).v)) :=
    (q'.big_iff d).symm.trans (extended_test q w q' e ((V.root M).mem (V.const E)))
  exact ⟨fun h => ⟨q'.sub h,(spec (q'.sub h)).mp h⟩,fun ⟨d,b⟩ => (spec d).mpr b⟩

theorem tensorNext_ultra (W : M.obj) {n : N M} {Q : M.obj}
    (q : Ultra M (Arrays M n.v) Q) (w : Ultra M (Deg M) (read M W n.v)) :
    Ultra M (Arrays M (S n).v) (TensorNext M W n Q) ∧
      ExtendLaw M n Q (read M W n.v) (TensorNext M W n Q) := by
  obtain ⟨R,r,e⟩ := extend_law_exists n q w
  rw [← tensorNext_eq_of_extend W q w r e]
  exact ⟨r,e⟩

def TensorStart (M : Model.{u}) : M.obj := (dirac_exists (empty_array M)).choose

theorem tensorStart_ultra (M : Model.{u}) :
    Ultra M (Arrays M (0 : N M).v) (TensorStart M) := (dirac_exists (empty_array M)).choose_spec.1

def TensorLawSpace (M : Model.{u}) : M.obj :=
  M.power (M.power (M.power (ProdObj M M.omega (Deg M))))

theorem finiteArray_bound (n : N M) {p : M.obj} (hp : M.mem p (Arrays M n.v)) :
    M.mem p (M.power (ProdObj M M.omega (Deg M))) := by
  have g := (arrays_spec _ _).mp hp
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (g.1 z).mp hz
  exact pair_mem (nat_sub_omega n _ hi) (g.2 i hi)

theorem tensorLawSpace_of_sub {Q : M.obj} {n : N M}
    (h : ∀ E, M.mem E Q → M.sub E (Arrays M n.v)) : M.mem Q (TensorLawSpace M) := by
  apply (M.power_spec _ _).mpr
  intro E e
  apply (M.power_spec _ _).mpr
  exact fun a ah => finiteArray_bound n (h E e a ah)

theorem tensorStart_bound (M : Model.{u}) : M.mem (TensorStart M) (TensorLawSpace M) :=
  tensorLawSpace_of_sub (fun _ e => (tensorStart_ultra M).sub e)

theorem tensorNext_bound (W : M.obj) (i : N M) (Q : M.obj) :
    M.mem (TensorNext M W i Q) (TensorLawSpace M) :=
  tensorLawSpace_of_sub (fun E h => ((tensorNext_spec W i Q E).mp h).1)

theorem dTensorUltra {X Q : Γ → M.obj} (dx : V A X) (dq : V A Q) :
    D A (fun t => Ultra M (X t) (Q t)) := by
  unfold Ultra
  refine D.and ?_ (D.and (dx.mem dq) (D.and (D.neg ((V.const M.empty).mem dq)) (D.and ?_ ?_)))
  · apply D.all
    exact ((V.last A).mem dq.up).imp (dSub (V.last A) dx.up)
  · apply D.all
    apply D.all
    apply D.all
    let a := (V.last A).up.up
    let b := (V.last A.up).up
    let t := V.last A.up.up
    let q := dq.up.up.up
    refine (a.mem q).imp ((b.mem q).imp ((dSub t dx.up.up.up).imp (D.imp ?_ (t.mem q))))
    apply D.all
    let x := V.last A.up.up.up
    exact (x.mem a.up).imp ((x.mem b.up).imp (x.mem t.up))
  · apply D.all
    let a := V.last A
    refine (dSub a dx.up).imp (D.or (a.mem dq.up) ?_)
    apply D.ex
    let b := V.last A.up
    refine (b.mem dq.up.up).and ?_
    apply D.all
    let x := V.last A.up.up
    exact (x.mem b.up).imp (D.neg (x.mem a.up.up))

end IU862.Native.Iteration
