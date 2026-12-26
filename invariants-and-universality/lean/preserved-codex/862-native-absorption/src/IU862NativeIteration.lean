import IU862NativeAbsorption

/-! The actual countable absorption iteration in the model's own omega. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

def MapSpace (M : Model.{u}) (X Y : M.obj) :=
  collect M fun g => Maps M X Y g

theorem mapSpace_spec (X Y g : M.obj) :
    M.mem g (MapSpace M X Y) ↔ Maps M X Y g := by
  apply collect_spec
  obtain ⟨C,e⟩ := sep (M.power (ProdObj M X Y)) (p:=Maps M X Y) (by unfold Maps GraphOn; iq)
  refine ⟨C,fun f => (e f).trans ⟨And.right,fun h => ⟨(M.power_spec _ _).mpr ?_,h⟩⟩⟩
  intro p hp
  obtain ⟨x,hx,rfl⟩ := (h.1 _).mp hp
  exact pair_mem hx (h.2 x hx)

def WitnessBank (M : Model.{u}) (F : M.obj) :=
  Maps M M.omega (MapSpace M (Deg M) (Deg M)) F

def Emit (M : Model.{u}) (F : M.obj) (i : N M) (d : M.obj) :=
  read M (read M F i.v) d

def Advance (M : Model.{u}) (F : M.obj) (i : N M) (d : M.obj) :=
  JoinDegree M d (Emit M F i d)

theorem emit_mem {F d : M.obj} (f : WitnessBank M F) (i : N M)
    (h : M.mem d (Deg M)) : M.mem (Emit M F i d) (Deg M) :=
  ((mapSpace_spec _ _ _).mp (f.2 _ i.ok)).2 _ h

theorem advance_mem {F d : M.obj} (f : WitnessBank M F) (i : N M)
    (h : M.mem d (Deg M)) : M.mem (Advance M F i d) (Deg M) := by
  obtain ⟨r,dr⟩ := (deg_spec _).mp h
  obtain ⟨s,ds⟩ := (deg_spec _).mp (emit_mem f i h)
  unfold Advance
  rw [ds,dr,join_degree_spec]
  exact (deg_spec _).mpr ⟨_,rfl⟩

variable {Γ : Type u} {A : Ctx M Γ}

theorem vEmit (F : M.obj) {i : Γ → N M} {d : Γ → M.obj}
    (vi : Num A i) (vd : V A d) : V A (fun t => Emit M F (i t) (d t)) :=
  ((V.const F).rd vi.v).rd vd

theorem vAdvance (F : M.obj) {i : Γ → N M} {d : Γ → M.obj}
    (vi : Num A i) (vd : V A d) : V A (fun t => Advance M F (i t) (d t)) :=
  vJoinDegree vd (vEmit F vi vd)

theorem dMaps {X Y : M.obj} {g : Γ → M.obj} (v : V A g) :
    D A (fun t => Maps M X Y (g t)) := by
  unfold Maps GraphOn
  apply D.and
  · apply D.all
    apply D.iff ((V.last A).mem v.up)
    apply D.ex
    exact ((V.last _).mem (V.const X)).and
      ((V.last A).up.eq ((V.last _).ord (v.up.up.rd (V.last _))))
  · apply D.all
    exact ((V.last A).mem (V.const X)).imp ((v.up.rd (V.last A)).mem (V.const Y))

def Trace (M : Model.{u}) (F x : M.obj) (n : N M) (g : M.obj) :=
  Maps M M.omega (Deg M) g ∧ read M g (0 : N M).v = x ∧
    ∀ i : N M, i < n → read M g (S i).v = Advance M F i (read M g i.v)

theorem dTrace (F : M.obj) {x g : Γ → M.obj} {n : Γ → N M}
    (vx : V A x) (vg : V A g) (vn : Num A n) :
    D A (fun t => Trace M F (x t) (n t) (g t)) := by
  unfold Trace
  refine (dMaps vg).and (((vg.rd (Num.const (0 : N M)).v).eq vx).and ?_)
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt vn.up).imp ((vg.up.rd i.s.v).eq (vAdvance F i (vg.up.rd i.v)))

/-- Use internal induction, not recursion on the external standard naturals. -/
theorem trace_exists {F x : M.obj} (f : WitnessBank M F) (hx : M.mem x (Deg M))
    (n : N M) : ∃ g, Trace M F x n g := by
  apply D.ind (r:=fun n => ∃ g, Trace M F x n g) _ _ _ n
  · apply D.ex
    exact dTrace F (V.const x) (V.last (base M)) (Num.norm (V.root M)).up
  · obtain ⟨g,hg,e⟩ := realize M.omega (Deg M) (fun _ => x) (V.const _) (fun _ _ => hx)
    exact ⟨g,hg,e _ (0 : N M).ok,fun i hi => (lt0 i hi).elim⟩
  · rintro k ⟨g,hg,zero,rec⟩
    let Next := fun i => if i = (S k).v then Advance M F k (read M g k.v) else read M g i
    have d : V (base M) Next := V.ite ((V.root M).eq (V.const _)) (V.const _)
      ((V.const g).rd (V.root M))
    obtain ⟨h,hh,e⟩ := realize M.omega (Deg M) Next d (by
      intro x j
      unfold Next
      split
      · exact advance_mem f k (hg.2 _ k.ok)
      · exact hg.2 _ j)
    refine ⟨h,hh,?_,?_⟩
    · rw [e _ (0 : N M).ok]
      unfold Next
      have eq : (0 : N M).v ≠ (S k).v := fun h => sn k (N.ext h.symm)
      exact (ite_eq_right eq).trans zero
    · intro i l
      rw [e _ (S i).ok,e _ i.ok]
      unfold Next
      rw [ite_eq_right (fun t => ne_of_lt l (N.ext t))]
      rcases ltS.mp l with rfl|p
      · rw [ite_eq_left rfl]
      · rw [ite_eq_right (fun t => ne_of_lt (ss.mpr p) (N.ext t)),rec _ p]

theorem traces_agree {F x g h : M.obj} {n m : N M}
    (u : Trace M F x n g) (w : Trace M F x m h)
    (i : N M) (hi : i ≤ n) (hj : i ≤ m) :
    read M g i.v = read M h i.v := by
  apply D.ind (r:=fun i => i ≤ n → i ≤ m → read M g i.v = read M h i.v) _
    (fun _ _ => u.2.1.trans w.2.1.symm) _ i hi hj
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const n)).imp ((j.le (Num.const m)).imp
      (((V.const g).rd j.v).eq ((V.const h).rd j.v)))
  · intro j ih a b
    have an := Sle.mp a
    have bm := Sle.mp b
    rw [u.2.2 j an,w.2.2 j bm,ih (.inr an) (.inr bm)]

def State (M : Model.{u}) (F x : M.obj) (n : N M) :=
  pick M.empty (fun y => ∃ g, Trace M F x n g ∧ y = read M g n.v)

theorem state_of_trace {F x g : M.obj} {n : N M} (u : Trace M F x n g) :
    State M F x n = read M g n.v := by
  apply pick_spec ⟨g,u,rfl⟩
  rintro y ⟨h,w,rfl⟩
  exact traces_agree w u n (refl _) (refl _)

theorem vState (F : M.obj) {x : Γ → M.obj} {n : Γ → N M}
    (vx : V A x) (vn : Num A n) : V A (fun t => State M F (x t) (n t)) := by
  apply V.pick (r:=fun t y => ∃ g, Trace M F (x t) (n t) g ∧ y = read M g (n t).v) (V.const _)
  apply D.ex
  exact (dTrace F vx.up.up (V.last _) vn.up.up).and
    ((V.last A).up.eq ((V.last _).rd vn.up.up.v))

theorem state_mem {F x : M.obj} (f : WitnessBank M F) (hx : M.mem x (Deg M))
    (n : N M) : M.mem (State M F x n) (Deg M) := by
  obtain ⟨g,hg⟩ := trace_exists f hx n
  rw [state_of_trace hg]
  exact hg.1.2 _ n.ok

theorem state_zero {F x : M.obj} (f : WitnessBank M F) (hx : M.mem x (Deg M)) :
    State M F x 0 = x := by
  obtain ⟨g,hg⟩ := trace_exists f hx 0
  exact (state_of_trace hg).trans hg.2.1

theorem state_succ {F x : M.obj} (f : WitnessBank M F) (hx : M.mem x (Deg M))
    (n : N M) : State M F x (S n) = Advance M F n (State M F x n) := by
  obtain ⟨g,hg⟩ := trace_exists f hx (S n)
  have h : Trace M F x n g :=
    ⟨hg.1,hg.2.1,fun i hi => hg.2.2 i (ltS.mpr (.inr hi))⟩
  rw [state_of_trace hg,state_of_trace h,hg.2.2 n (next _)]

def InternalGraph (M : Model.{u}) (I : M.obj) (H : M.obj → M.obj) :=
  collect M fun p => ∃ i, M.mem i I ∧ p = M.ordered i (H i)

theorem internal_graph_spec {I : M.obj} {H : M.obj → M.obj} (d : V (base M) H) :
    GraphOn M I (InternalGraph M I H) H :=
  collect_spec _ (replace I ((V.root M).ord d))

def StateRun (M : Model.{u}) (F x : M.obj) :=
  InternalGraph M M.omega (fun i => State M F x (asN M i))

def Outcome (M : Model.{u}) (F x : M.obj) (i : N M) :=
  Emit M F i (State M F x i)

def Prefix (M : Model.{u}) (F x I : M.obj) :=
  InternalGraph M I (fun i => Outcome M F x (asN M i))

theorem prefix_graph (F x I : M.obj) :
    GraphOn M I (Prefix M F x I) (fun i => Outcome M F x (asN M i)) :=
  internal_graph_spec (vEmit F (Num.norm (V.root M))
    (vState F (V.const x) (Num.norm (V.root M))))

theorem state_run_graph (F x : M.obj) :
    GraphOn M M.omega (StateRun M F x) (fun i => State M F x (asN M i)) :=
  internal_graph_spec (vState F (V.const x) (Num.norm (V.root M)))

theorem maps_of_graph {X Y g : M.obj} {F : M.obj → M.obj}
    (h : GraphOn M X g F) (vals : ∀ i, M.mem i X → M.mem (F i) Y) :
    Maps M X Y g := by
  constructor
  · intro p
    exact (h p).trans ⟨by rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,by rw [at_read h hi]⟩,
      by rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,by rw [at_read h hi]⟩⟩
  · intro i hi
    rw [at_read h hi]
    exact vals i hi

theorem prefix_mem {F x I : M.obj} (f : WitnessBank M F) (hx : M.mem x (Deg M))
    : M.mem (Prefix M F x I) (Arrays M I) := by
  apply (arrays_spec _ _).mpr (maps_of_graph (prefix_graph F x I) ?_)
  intro i _
  exact emit_mem f _ (state_mem f hx _)

theorem prefix_read {F x I : M.obj} {i : N M}
    (hi : M.mem i.v I) :
    read M (Prefix M F x I) i.v = Outcome M F x i := by
  rw [at_read (prefix_graph F x I) hi,asN_v]

theorem prefix_restrict {F x I J : M.obj} (small : M.sub I J) (z : M.obj) :
    M.mem z (Prefix M F x I) ↔
      M.mem z (Prefix M F x J) ∧ M.mem (First M z) I := by
  rw [prefix_graph F x I,prefix_graph F x J]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,small _ hi,rfl⟩,by rwa [first_ord]⟩
  · rintro ⟨⟨i,_,rfl⟩,h⟩
    rw [first_ord] at h
    exact ⟨i,h,rfl⟩

/-- A single graph in M realizes the whole run and its actual output;
every supplied initial domain is the literal restriction. -/
theorem coded_run {F x : M.obj} (f : WitnessBank M F) (hx : M.mem x (Deg M)) :
    Maps M M.omega (Deg M) (StateRun M F x) ∧
    Maps M M.omega (Deg M) (Prefix M F x M.omega) ∧
    read M (StateRun M F x) (0 : N M).v = x ∧
    ∀ i : N M,
      read M (Prefix M F x M.omega) i.v = Emit M F i (read M (StateRun M F x) i.v) ∧
      read M (StateRun M F x) (S i).v =
        JoinDegree M (read M (StateRun M F x) i.v) (read M (Prefix M F x M.omega) i.v) := by
  let h := state_run_graph (M:=M) F x
  have e (i : N M) : read M (StateRun M F x) i.v = State M F x i :=
    (at_read h i.ok).trans (by rw [asN_v])
  refine ⟨maps_of_graph h (fun i _ => state_mem f hx _),
    (arrays_spec _ _).mp (prefix_mem f hx),(e _).trans (state_zero f hx),?_⟩
  intro i
  rw [e _,e _,prefix_read i.ok]
  exact ⟨rfl,state_succ f hx i⟩


theorem vPrefix (F : M.obj) {x I : Γ → M.obj} (vx : V A x) (dI : V A I) :
    V A (fun t => Prefix M F (x t) (I t)) := by
  apply V.spec (r:=fun t g => GraphOn M (I t) g (fun i => Outcome M F (x t) (asN M i)))
  · unfold GraphOn Outcome
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    apply D.and ((V.last _).mem dI.up.up.up)
    apply V.eq (V.last _).up
    let n := Num.norm (V.last A.up.up)
    exact (V.last _).ord (vEmit F n (vState F vx.up.up.up n))
  · exact fun t g => ⟨fun h => M.ext _ _ fun z => (h z).trans (prefix_graph F _ _ z).symm,
      by rintro rfl; exact prefix_graph F _ _⟩

theorem succ_mem_iff (n : N M) (x : M.obj) : M.mem x (S n).v ↔ x = n.v ∨ M.mem x n.v := by
  change M.mem x (M.sUnion (M.pair n.v (M.pair n.v n.v))) ↔ _
  simp only [M.union_spec,M.pair_spec]
  constructor
  · rintro ⟨y,e|e,k⟩
    · exact .inr (e ▸ k)
    · exact .inl (((M.pair_spec _ _ _).mp (e ▸ k)).elim id id)
  · rintro (rfl|h)
    · exact ⟨_,.inr rfl,(M.pair_spec _ _ _).mpr (.inl rfl)⟩
    · exact ⟨_,.inl rfl,h⟩

theorem nat_sub_omega (n : N M) : M.sub n.v M.omega := by
  apply D.ind (r:=fun q => M.sub q.v M.omega) _ _ _ n
  · apply D.all
    exact ((V.last _).mem (Num.norm (V.root M)).up.v).imp
      ((V.last _).mem (V.const M.omega))
  · exact fun x hx => (M.empty_spec x hx).elim
  · intro k ih x hx
    rcases (succ_mem_iff k x).mp hx with rfl|h
    · exact k.ok
    · exact ih _ h

def AppValue (M : Model.{u}) (n : N M) (p y i : M.obj) :=
  if i = n.v then y else read M p i

def Append (M : Model.{u}) (n : N M) (p y : M.obj) :=
  InternalGraph M (S n).v (AppValue M n p y)

theorem vAppValue {n : Γ → N M} {p y i : Γ → M.obj}
    (dn : Num A n) (dp : V A p) (dy : V A y) (di : V A i) :
    V A (fun t => AppValue M (n t) (p t) (y t) (i t)) :=
  V.ite (di.eq dn.v) dy (dp.rd di)

theorem append_graph (n : N M) (p y : M.obj) :
    GraphOn M (S n).v (Append M n p y) (AppValue M n p y) :=
  internal_graph_spec (vAppValue (Num.const _) (V.const _) (V.const _) (V.root M))

theorem vAppend {n : Γ → N M} {p y : Γ → M.obj}
    (dn : Num A n) (dp : V A p) (dy : V A y) :
    V A (fun t => Append M (n t) (p t) (y t)) := by
  apply V.spec (r:=fun t g => GraphOn M (S (n t)).v g (AppValue M (n t) (p t) (y t)))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    apply D.and ((V.last _).mem dn.up.up.up.s.v)
    apply V.eq (V.last _).up
    exact (V.last _).ord (vAppValue dn.up.up.up dp.up.up.up dy.up.up.up (V.last _))
  · exact fun t g => ⟨fun h => M.ext _ _ fun z => (h z).trans (append_graph _ _ _ z).symm,
      by rintro rfl; exact append_graph _ _ _⟩

theorem append_mem (n : N M) {p y : M.obj}
    (hp : M.mem p (Arrays M n.v)) (hy : M.mem y (Deg M)) :
    M.mem (Append M n p y) (Arrays M (S n).v) := by
  apply (arrays_spec _ _).mpr (maps_of_graph (append_graph _ _ _) ?_)
  intro i hi
  rcases (succ_mem_iff _ _).mp hi with rfl|h
  · simpa only [AppValue,ite_true] using hy
  · have e : i ≠ n.v := fun q => ir n (show M.mem n.v n.v from q ▸ h)
    unfold AppValue
    rw [ite_eq_right e]
    exact ((arrays_spec _ _).mp hp).2 _ h

theorem prefix_append (F x : M.obj) (n : N M) :
    Prefix M F x (S n).v = Append M n (Prefix M F x n.v) (Outcome M F x n) := by
  apply M.ext
  intro z
  rw [prefix_graph F x (S n).v,append_graph]
  have op (i : M.obj) (h : M.mem i (S n).v) :
      AppValue M n (Prefix M F x n.v) (Outcome M F x n) i = Outcome M F x (asN M i) := by
    rcases (succ_mem_iff _ _).mp h with rfl|h
    · rw [AppValue,ite_eq_left rfl,asN_v]
    · have e : i ≠ n.v := fun q => ir n (show M.mem n.v n.v from q ▸ h)
      rw [AppValue,ite_eq_right e,at_read (prefix_graph F x _) h]
  exact exists_congr fun i => and_congr_right fun h => by rw [op i h]

def PrefixState (M : Model.{u}) (F x : M.obj) (n : N M) :=
  M.ordered (Prefix M F x n.v) (State M F x n)

def PrefixStateGraph (M : Model.{u}) (F : M.obj) (n : N M) :=
  InternalGraph M (Deg M) (fun x => PrefixState M F x n)

theorem vPrefixState (F : M.obj) {x : Γ → M.obj} {n : Γ → N M}
    (vx : V A x) (dn : Num A n) : V A (fun t => PrefixState M F (x t) (n t)) :=
  (vPrefix F vx dn.v).ord (vState F vx dn)

theorem prefixState_map {F : M.obj} (f : WitnessBank M F) (n : N M) :
    Maps M (Deg M) (ProdObj M (Arrays M n.v) (Deg M)) (PrefixStateGraph M F n) ∧
      ∀ x, M.mem x (Deg M) → read M (PrefixStateGraph M F n) x = PrefixState M F x n := by
  have g : GraphOn M (Deg M) (PrefixStateGraph M F n) (fun x => PrefixState M F x n) :=
    internal_graph_spec (vPrefixState F (V.root M) (Num.const n))
  exact ⟨maps_of_graph g (fun x h => pair_mem (prefix_mem f h) (state_mem f h n)),
    fun _ => at_read g⟩

end IU862.Native.Iteration
end
