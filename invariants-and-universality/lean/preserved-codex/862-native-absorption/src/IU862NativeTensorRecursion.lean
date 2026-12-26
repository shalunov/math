import IU862NativeTensorStep

/-! Internal, definable recursion of the arbitrary finite tensor law, with
one honest graph on the model's omega, including nonstandard stages. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500

def TensorTrace (M : Model.{u}) (W : M.obj) (n : N M) (G : M.obj) :=
  Maps M M.omega (TensorLawSpace M) G ∧ read M G (0 : N M).v = TensorStart M ∧
    ∀ i : N M, i < n → read M G (S i).v = TensorNext M W i (read M G i.v)

theorem dTensorTrace (W : M.obj) {G : Γ → M.obj} {n : Γ → N M}
    (dG : V A G) (dn : Num A n) : D A (fun t => TensorTrace M W (n t) (G t)) := by
  unfold TensorTrace
  refine (dMaps dG).and (((dG.rd (Num.const (0 : N M)).v).eq (V.const (TensorStart M))).and ?_)
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt dn.up).imp ((dG.up.rd i.s.v).eq (vTensorNext W i (dG.up.rd i.v)))

theorem tensorTrace_exists (W : M.obj) (n : N M) : ∃ G, TensorTrace M W n G := by
  apply D.ind (r:=fun n => ∃ G, TensorTrace M W n G) _ _ _ n
  · apply D.ex
    exact dTensorTrace W (V.last (base M)) (Num.norm (V.root M)).up
  · obtain ⟨G,h,e⟩ := realize M.omega (TensorLawSpace M) (fun _ => TensorStart M)
      (V.const _) (fun _ _ => tensorStart_bound M)
    exact ⟨G,h,e _ (0 : N M).ok,fun i hi => (lt0 i hi).elim⟩
  · rintro k ⟨G,h,zero,rec⟩
    let f := fun i => if i = (S k).v then TensorNext M W k (read M G k.v) else read M G i
    have d : V (base M) f := V.ite ((V.root M).eq (V.const _)) (V.const _)
      ((V.const G).rd (V.root M))
    obtain ⟨H,hH,e⟩ := realize M.omega (TensorLawSpace M) f d (by
      intro i hi
      unfold f
      split
      · exact tensorNext_bound W k _
      · exact h.2 i hi)
    refine ⟨H,hH,?_,?_⟩
    · rw [e _ (0 : N M).ok]
      unfold f
      have ne : (0 : N M).v ≠ (S k).v := fun e => sn k (N.ext e.symm)
      exact (ite_eq_right ne).trans zero
    · intro i l
      rw [e _ (S i).ok,e _ i.ok]
      unfold f
      rw [ite_eq_right (fun t => ne_of_lt l (N.ext t))]
      rcases ltS.mp l with rfl|p
      · rw [ite_eq_left rfl]
      · rw [ite_eq_right (fun t => ne_of_lt (ss.mpr p) (N.ext t)),rec _ p]

theorem tensorTraces_agree {W G H : M.obj} {n m : N M}
    (a : TensorTrace M W n G) (b : TensorTrace M W m H) (i : N M)
    (hi : i ≤ n) (hj : i ≤ m) : read M G i.v = read M H i.v := by
  apply D.ind (r:=fun i => i ≤ n → i ≤ m → read M G i.v = read M H i.v) _
    (fun _ _ => a.2.1.trans b.2.1.symm) _ i hi hj
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const n)).imp ((j.le (Num.const m)).imp
      (((V.const G).rd j.v).eq ((V.const H).rd j.v)))
  · intro j ih l r
    have an := Sle.mp l
    have bm := Sle.mp r
    rw [a.2.2 j an,b.2.2 j bm,ih (.inr an) (.inr bm)]

def TensorState (M : Model.{u}) (W : M.obj) (n : N M) :=
  pick M.empty (fun y => ∃ G, TensorTrace M W n G ∧ y = read M G n.v)

theorem tensorState_of_trace {W G : M.obj} {n : N M} (a : TensorTrace M W n G) :
    TensorState M W n = read M G n.v := by
  apply pick_spec ⟨G,a,rfl⟩
  rintro y ⟨H,b,rfl⟩
  exact tensorTraces_agree b a n (refl _) (refl _)

theorem vTensorState (W : M.obj) {n : Γ → N M} (dn : Num A n) :
    V A (fun t => TensorState M W (n t)) := by
  apply V.pick (r:=fun t y => ∃ G, TensorTrace M W (n t) G ∧ y = read M G (n t).v) (V.const _)
  apply D.ex
  exact (dTensorTrace W (V.last _) dn.up.up).and
    ((V.last A).up.eq ((V.last _).rd dn.up.up.v))

theorem tensorState_bound (W : M.obj) (n : N M) :
    M.mem (TensorState M W n) (TensorLawSpace M) := by
  obtain ⟨G,h⟩ := tensorTrace_exists W n
  rw [tensorState_of_trace h]
  exact h.1.2 _ n.ok

theorem tensorState_zero (W : M.obj) : TensorState M W 0 = TensorStart M := by
  obtain ⟨G,h⟩ := tensorTrace_exists W 0
  exact (tensorState_of_trace h).trans h.2.1

theorem tensorState_succ (W : M.obj) (n : N M) :
    TensorState M W (S n) = TensorNext M W n (TensorState M W n) := by
  obtain ⟨G,h⟩ := tensorTrace_exists W (S n)
  have g : TensorTrace M W n G :=
    ⟨h.1,h.2.1,fun i hi => h.2.2 i (ltS.mpr (.inr hi))⟩
  rw [tensorState_of_trace h,tensorState_of_trace g,h.2.2 n (next _)]

theorem tensorState_ultra (W : M.obj) (w : ∀ n : N M, Ultra M (Deg M) (read M W n.v))
    (n : N M) : Ultra M (Arrays M n.v) (TensorState M W n) := by
  apply D.ind (r:=fun i : N M => Ultra M (Arrays M i.v) (TensorState M W i)) _ _ _ n
  · let j := Num.norm (V.root M)
    exact dTensorUltra (vArrays j.v) (vTensorState W j)
  · rw [tensorState_zero W]
    exact tensorStart_ultra M
  · intro j h
    rw [tensorState_succ W j]
    exact (tensorNext_ultra W h (w j)).1

theorem tensorState_extends (W : M.obj) (w : ∀ n : N M, Ultra M (Deg M) (read M W n.v))
    (n : N M) : ExtendLaw M n (TensorState M W n) (read M W n.v) (TensorState M W (S n)) := by
  rw [tensorState_succ W n]
  exact (tensorNext_ultra W (tensorState_ultra W w n) (w n)).2

def TensorRoster (M : Model.{u}) (W : M.obj) :=
  InternalGraph M M.omega (fun i => TensorState M W (asN M i))

theorem tensorRoster_graph (W : M.obj) :
    GraphOn M M.omega (TensorRoster M W) (fun i => TensorState M W (asN M i)) :=
  internal_graph_spec (vTensorState W (Num.norm (V.root M)))

theorem tensorRoster_maps (W : M.obj) : Maps M M.omega (TensorLawSpace M) (TensorRoster M W) :=
  maps_of_graph (tensorRoster_graph W) (fun i _ => tensorState_bound W (asN M i))

theorem tensorRoster_read (W : M.obj) (n : N M) :
    read M (TensorRoster M W) n.v = TensorState M W n := by
  rw [at_read (tensorRoster_graph W) n.ok,asN_v]

end IU862.Native.Iteration
