import IU862CountableJoin

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4300000
set_option maxRecDepth 6200

/-- Pairwise commutation is tested only on actual internal relations. -/
def Cross (M : Model.{u}) (U V : M.obj) :=
  ∀ H, (Big M U fun x => Big M V fun y => M.atPair H x y) ↔
    (Big M V fun y => Big M U fun x => M.atPair H x y)

theorem dCross {U V' : Γ → M.obj} (u : V A U) (v : V A V') :
    D A (fun t => Cross M (U t) (V' t)) := by
  apply D.all
  apply D.iff
  · apply dBigVar u.up
    apply dBigVar v.up.up
    exact ((V.last A.up).up.ord (V.last _)).mem (V.last A).up.up
  · apply dBigVar v.up
    apply dBigVar u.up.up
    exact ((V.last _).ord (V.last A.up).up).mem (V.last A).up.up

theorem Cross.test {X Y U W : M.obj} (h : Cross M U W)
    (u : Ultra M X U) (w : Ultra M Y W) (p : M.obj → M.obj → Prop)
    (d : D (base M) (fun z => p (First M z) (Second M z))) :
    (Big M U fun x => Big M W fun y => p x y) ↔
      Big M W fun y => Big M U fun x => p x y := by
  obtain ⟨H,e⟩ := sep (ProdObj M X Y) d
  have he (x y : M.obj) (hx : M.mem x X) (hy : M.mem y Y) :
      M.atPair H x y ↔ p x y := by
    rw [Sets.atPair,e,first_ord,second_ord,and_iff_right (pair_mem hx hy)]
  exact (big_congr u (fun x hx => big_congr w (fun y hy => he x y hx hy))).symm.trans
    ((h H).trans (big_congr w (fun y hy => big_congr u (fun x hx => he x y hx hy))))

theorem bigDiracZero {Q : M.obj} (q : Ultra M (Arrays M (0 : N M).v) Q) (p : M.obj → Prop) :
    Big M Q p ↔ p M.empty := by
  obtain ⟨D,d,e⟩ := dirac_exists (empty_array M)
  rw [empty_array_ultra_eq q d]
  exact dirac_big d (empty_array M) e p

/-- Moving one independent factor across an arbitrary internally finite prefix. -/
theorem cross_prefix {W Q U X : M.obj} (f : FiniteTensorRoster M Q W)
    (u : Ultra M X U) (h : ∀ j : N M, Cross M U (read M W j.v)) (n : N M) :
    Cross M U (read M Q n.v) := by
  obtain ⟨_,_,q,w,step,_⟩ := f
  apply D.ind (r:=fun i : N M => Cross M U (read M Q i.v)) _ _ _ n
  · exact dCross (V.const U) ((V.const Q).rd (Num.norm (V.root M)).v)
  · intro H
    rw [bigDiracZero (q 0)]
    exact big_congr u fun x _ => bigDiracZero (q 0) _
  · intro i ih H
    let R := fun x p y => M.atPair H x (Append M i p y)
    have ext (x : M.obj) := extended_test (q i) (w i) (q (S i)) (step i)
      (p:=M.atPair H x) (((V.const x).ord (V.root M)).mem (V.const H))
    refine (big_congr u (fun x _ => ext x)).trans ?_
    refine (ih.test u (q i) (fun x p => Big M (read M W i.v) (R x p)) ?_).trans ?_
    · apply dBig
      exact ((vFirst (V.root M)).up.ord (vAppend (Num.const i)
        (vSecond (V.root M)).up (V.last _))).mem (V.const H)
    refine Iff.trans ?_ (extended_test (q i) (w i) (q (S i)) (step i)
      (p:=fun p => Big M U fun x => M.atPair H x p) ?_).symm
    · apply big_congr (q i)
      intro p _
      exact (h i).test u (w i) (fun x y => R x p y)
        (((vFirst (V.root M)).ord (vAppend (Num.const i)
          (V.const p) (vSecond (V.root M)))).mem (V.const H))
    · apply dBig
      exact ((V.last _).ord (V.root M).up).mem (V.const H)

theorem numDivPair {i : Γ → N M} (di : Num A i) :
    Num A (fun t => div2 (i t)) := by
  apply Num.iter (s:=fun _ => toggle) (Num.const (cp 0 0)) di
  let p := Num.norm (V.last A.up)
  exact Num.cond (p.hi.eq (Num.const 0)) (p.lo.cp (Num.const 1)) (p.lo.s.cp (Num.const 0))

def WeaveValue (M : Model.{u}) (x y i : M.obj) :=
  let d := div2 (asN M i)
  if hi d = 0 then read M x (lo d).v else read M y (lo d).v

theorem vWeaveValue {x y i : Γ → M.obj} (dx : V A x) (dy : V A y) (di : V A i) :
    V A (fun t => WeaveValue M (x t) (y t) (i t)) := by
  let d := numDivPair (Num.norm di)
  exact V.ite (d.hi.eq (Num.const 0)) (dx.rd d.lo.v) (dy.rd d.lo.v)

theorem weaveEven (x y : M.obj) (i : N M) :
    WeaveValue M x y (ev i).v = read M x i.v := by
  simp only [WeaveValue,asN_v,div_even,lo_cp,hi_cp,ite_true]

theorem weaveOdd (x y : M.obj) (i : N M) :
    WeaveValue M x y (S (ev i)).v = read M y i.v := by
  simp only [WeaveValue,asN_v,div_odd,lo_cp,hi_cp,ite_eq_right (show (1 : N M) ≠ 0 from sn 0)]

def Weave (M : Model.{u}) (I x y : M.obj) :=
  InternalGraph M I (WeaveValue M x y)

theorem weave_graph (I x y : M.obj) :
    GraphOn M I (Weave M I x y) (WeaveValue M x y) :=
  internal_graph_spec (vWeaveValue (V.const x) (V.const y) (V.root M))

theorem vWeave {I x y : Γ → M.obj} (di : V A I) (dx : V A x) (dy : V A y) :
    V A (fun t => Weave M (I t) (x t) (y t)) := by
  apply V.spec (r:=fun t g => GraphOn M (I t) g (WeaveValue M (x t) (y t)))
  · unfold GraphOn
    apply D.all; apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    exact ((V.last _).mem di.up.up.up).and
      ((V.last A.up).up.eq ((V.last _).ord (vWeaveValue dx.up.up.up dy.up.up.up (V.last _))))
  · exact fun t g => ⟨fun h => M.ext _ _ fun z => (h z).trans (weave_graph _ _ _ z).symm,
      by rintro rfl; exact weave_graph _ _ _⟩

theorem weaveMaps {x y Y : M.obj} (hx : Maps M M.omega Y x) (hy : Maps M M.omega Y y) :
    Maps M M.omega Y (Weave M M.omega x y) := by
  apply maps_of_graph (weave_graph _ _ _)
  intro i _
  unfold WeaveValue
  dsimp only
  split
  · exact hx.2 _ (N.ok _)
  · exact hy.2 _ (N.ok _)

theorem weaveReadE (x y : M.obj) (i : N M) :
    read M (Weave M M.omega x y) (ev i).v = read M x i.v := by
  rw [at_read (weave_graph _ _ _) (ev i).ok,weaveEven]

theorem weaveReadO (x y : M.obj) (i : N M) :
    read M (Weave M M.omega x y) (S (ev i)).v = read M y i.v := by
  rw [at_read (weave_graph _ _ _) (S (ev i)).ok,weaveOdd]

theorem weaveRows {laws W : M.obj} (r : GenuineRepresentingRows M laws W) :
    GenuineRepresentingRows M (Weave M M.omega laws laws) (Weave M M.omega W W) := by
  refine ⟨weaveMaps r.1 r.1,weaveMaps r.2.1 r.2.1,fun i => ?_⟩
  obtain ⟨j,rfl|rfl⟩ := parity i
  · rw [weaveReadE,weaveReadE]; exact r.2.2 j
  · rw [weaveReadO,weaveReadO]; exact r.2.2 j

theorem weaveInjective {x y x' y' : M.obj} (hx : M.mem x (Arrays M M.omega))
    (hy : M.mem y (Arrays M M.omega)) (hx' : M.mem x' (Arrays M M.omega))
    (hy' : M.mem y' (Arrays M M.omega))
    (e : Weave M M.omega x y = Weave M M.omega x' y') : x = x' ∧ y = y' := by
  constructor
  · apply maps_eq_at ((arrays_spec _ _).mp hx) ((arrays_spec _ _).mp hx')
    intro i hi
    exact (weaveReadE x y ⟨i,hi⟩).symm.trans (by rw [e,weaveReadE])
  · apply maps_eq_at ((arrays_spec _ _).mp hy) ((arrays_spec _ _).mp hy')
    intro i hi
    exact (weaveReadO x y ⟨i,hi⟩).symm.trans (by rw [e,weaveReadO])

theorem beforeDouble {j n : N M} (h : ev j < ev n) : j < n := by
  rcases split_lt j n with l | r
  · exact l
  · exact (nlt (ll (monoL n r) (monoR j r)) h).elim

theorem readAppendOld {i n : N M} (h : i < n) (p x : M.obj) :
    read M (Append M n p x) i.v = read M p i.v := by
  rw [at_read (append_graph _ _ _) (show M.mem i.v (S n).v from ltS.mpr (.inr h))]
  exact ite_eq_right (show i.v ≠ n.v from fun e => ne_of_lt h (N.ext e))

theorem readAppendLast (i : N M) (p x : M.obj) :
    read M (Append M i p x) i.v = x := by
  rw [at_read (append_graph _ _ _) (show M.mem i.v (S i).v from next i)]
  exact ite_eq_left rfl

theorem weaveExt {n : N M} {x y a : M.obj}
    (ha : M.mem a (Arrays M (ev n).v))
    (le : ∀ i : N M, i < n → read M a (ev i).v = read M x i.v)
    (lo' : ∀ i : N M, i < n → read M a (S (ev i)).v = read M y i.v) :
    a = Weave M (ev n).v x y := by
  have h (k : M.obj) (hk : M.mem k (ev n).v) :
      read M a k = WeaveValue M x y k := by
    suffices ∀ j : N M, j < ev n → read M a j.v = WeaveValue M x y j.v from
      this ⟨k,nat_sub_omega _ _ hk⟩ hk
    intro j hj
    obtain ⟨i,rfl|rfl⟩ := parity j
    · rw [weaveEven,le i (beforeDouble hj)]
    · rw [weaveOdd,lo' i (beforeDouble (llt (.inr (next _)) hj))]
  apply M.ext
  intro z
  rw [((arrays_spec _ _).mp ha).1,weave_graph]
  exact exists_congr fun i => and_congr_right fun hi => by rw [h i hi]

theorem weaveFinite {n : N M} {x y : M.obj} (hx : M.mem x (Arrays M n.v))
    (hy : M.mem y (Arrays M n.v)) :
    M.mem (Weave M (ev n).v x y) (Arrays M (ev n).v) := by
  apply (arrays_spec _ _).mpr
  apply maps_of_graph (weave_graph _ _ _)
  intro k hk
  suffices ∀ j : N M, j < ev n → M.mem (WeaveValue M x y j.v) (Deg M) from
    this ⟨k,nat_sub_omega _ _ hk⟩ hk
  intro j hj
  obtain ⟨i,rfl|rfl⟩ := parity j
  · rw [weaveEven]; exact ((arrays_spec _ _).mp hx).2 _ (beforeDouble hj)
  · rw [weaveOdd]; exact ((arrays_spec _ _).mp hy).2 _ (beforeDouble (llt (.inr (next _)) hj))

theorem weaveAppend {n : N M} {x y a b : M.obj} (hx : M.mem x (Arrays M n.v))
    (hy : M.mem y (Arrays M n.v)) (ha : M.mem a (Deg M)) (hb : M.mem b (Deg M)) :
    Append M (S (ev n)) (Append M (ev n) (Weave M (ev n).v x y) a) b =
    Weave M (ev (S n)).v (Append M n x a) (Append M n y b) := by
  apply weaveExt
  · rw [evS]; exact append_mem _ (append_mem _ (weaveFinite hx hy) ha) hb
  · intro i hi
    rcases ltS.mp hi with rfl | h
    · rw [readAppendOld (next _),readAppendLast,readAppendLast]
    · have he : ev i < ev n := llt (.inr (next _)) (evlt h)
      rw [readAppendOld (ltS.mpr (.inr he)),readAppendOld he,readAppendOld h,
        at_read (weave_graph _ _ _) he,weaveEven]
  · intro i hi
    rcases ltS.mp hi with rfl | h
    · rw [readAppendLast,readAppendLast]
    · rw [readAppendOld (ltS.mpr (.inr (evlt h))),readAppendOld (evlt h),readAppendOld h,
        at_read (weave_graph _ _ _) (evlt h),weaveOdd]

end IU862.Native.Arithmetic
end
