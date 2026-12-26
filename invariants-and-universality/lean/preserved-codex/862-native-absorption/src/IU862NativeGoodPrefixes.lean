import IU862NativeUniqueness

/-! Construct the actual trivial-placement finite-prefix test bank
from a good-prefix code, and its coherent internal branch. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2800000
set_option maxRecDepth 4800

def GoodWord (M : Model.{u}) (H : M.obj) (n : N M) (p : M.obj) (w : N M) :=
  lo w = n ∧ M.mem (M.ordered p w.v) (read M H n.v)

def ExtendsGood (M : Model.{u}) (H : M.obj) (n : N M) (p : M.obj) :=
  ∀ w : N M, GoodWord M H n (Restrict M n.v p) w →
    ∃ v : N M, Pre w v ∧ GoodWord M H (S n) p v

variable {Γ : Type u} {A : Ctx M Γ}

theorem dGoodWord (H : M.obj) {n w : Γ → N M} {p : Γ → M.obj}
    (dn : Num A n) (dp : V A p) (dw : Num A w) :
    D A (fun t => GoodWord M H (n t) (p t) (w t)) :=
  (dw.lo.eq dn).and ((dp.ord dw.v).mem ((V.const H).rd dn.v))

theorem dExtendsGood (H : M.obj) {n : Γ → N M} {p : Γ → M.obj}
    (dn : Num A n) (dp : V A p) : D A (fun t => ExtendsGood M H (n t) (p t)) := by
  apply D.allN
  let w := Num.norm (V.last A)
  apply D.imp (dGoodWord H dn.up (vRestrict dn.up.v dp.up) w)
  apply D.exN
  let v := Num.norm (V.last A.up)
  exact (D.pre w.up v).and (dGoodWord H dn.up.up.s dp.up.up v)

/-- n=0 gives the test of the initial empty raw prefix, on
one degree coordinate. Every subsequent test has its literal
domain the first n+1 degree coordinates. -/
def PrefixTest (M : Model.{u}) (H : M.obj) (n : N M) :=
  collect M fun p => M.mem p (Arrays M (S n).v) ∧ ExtendsGood M H n p

theorem prefixTest_spec (H : M.obj) (n : N M) (p : M.obj) :
    M.mem p (PrefixTest M H n) ↔ M.mem p (Arrays M (S n).v) ∧ ExtendsGood M H n p :=
  collect_spec _ (sep _ (dExtendsGood H (Num.const n) (V.root M))) _

theorem vPrefixTest (H : M.obj) {n : Γ → N M} (dn : Num A n) :
    V A (fun t => PrefixTest M H (n t)) := by
  apply V.spec (r:=fun t Q => ∀ p, M.mem p Q ↔
    M.mem p (Arrays M (S (n t)).v) ∧ ExtendsGood M H (n t) p)
  · apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    exact ((V.last _).mem (vArrays dn.up.up.s.v)).and
      (dExtendsGood H dn.up.up (V.last _))
  · exact fun t Q => ⟨fun h => M.ext _ _ fun p => (h p).trans (prefixTest_spec H _ _).symm,
      by rintro rfl; exact prefixTest_spec H _⟩

/-- Store the empty-prefix test as the whole empty-array space.
Stage n+1 stores the true good-extension test at n. -/
def StoredTest (M : Model.{u}) (H : M.obj) (n : N M) :=
  if n = 0 then Arrays M (0 : N M).v else PrefixTest M H (pred n)

theorem vStoredTest (H : M.obj) {n : Γ → N M} (dn : Num A n) :
    V A (fun t => StoredTest M H (n t)) :=
  V.ite (dn.eq (Num.const 0)) (V.const _) (vPrefixTest H dn.pred)

theorem storedTest_succ (H : M.obj) (n : N M) :
    StoredTest M H (S n) = PrefixTest M H n := by
  rw [StoredTest,ite_eq_right (sn _),pred_s]

def GoodTestBank (M : Model.{u}) (H : M.obj) :=
  InternalGraph M M.omega (fun i => StoredTest M H (asN M i))

theorem goodTestBank_read (H : M.obj) (n : N M) :
    read M (GoodTestBank M H) n.v = StoredTest M H n := by
  have g : GraphOn M M.omega (GoodTestBank M H) (fun i => StoredTest M H (asN M i)) :=
    internal_graph_spec (vStoredTest H (Num.norm (V.root M)))
  rw [at_read g n.ok,asN_v]

theorem goodTestBank_maps (H : M.obj) :
    Maps M M.omega (M.power (M.power (M.power
      (M.power (M.sUnion (M.pair M.omega (Deg M))))))) (GoodTestBank M H) := by
  have g : GraphOn M M.omega (GoodTestBank M H) (fun i => StoredTest M H (asN M i)) :=
    internal_graph_spec (vStoredTest H (Num.norm (V.root M)))
  apply maps_of_graph g
  intro i hi
  apply (M.power_spec _ _).mpr
  intro P hP
  apply (M.power_spec _ _).mpr
  intro z hz
  unfold StoredTest at hP
  split at hP
  next z0 =>
    obtain ⟨a,ha,rfl⟩ := (((arrays_spec _ _).mp hP).1 z).mp hz
    exact (M.empty_spec _ ha).elim
  next z0 =>
    have m := ((arrays_spec _ _).mp ((prefixTest_spec H _ _).mp hP).1)
    obtain ⟨x,hx,rfl⟩ := (m.1 _).mp hz
    exact pair_bound (nat_sub_omega _ _ hx) (m.2 _ hx)

theorem restrict_restrict {I J : M.obj} (p : M.obj) (h : M.sub I J) :
    Restrict M I (Restrict M J p) = Restrict M I p := by
  apply M.ext
  intro z
  rw [restrict_graph,restrict_graph]
  exact exists_congr fun i => and_congr_right fun hi => by
    rw [at_read (restrict_graph J p) (h i hi)]

theorem restrict_zero (p : M.obj) : Restrict M (0 : N M).v p = M.empty := by
  apply M.ext
  intro q
  rw [restrict_graph]
  exact ⟨fun ⟨i,hi,_⟩ => (M.empty_spec i hi).elim,fun h => (M.empty_spec q h).elim⟩

def Available (M : Model.{u}) (H x : M.obj) (n w : N M) :=
  GoodWord M H n (Restrict M n.v x) w

def NextWord (M : Model.{u}) (H x : M.obj) (n w : N M) :=
  pred (ShiftedIndex (fun v p => Pre (hi (asN M p)) v ∧
    Available M H x (S (lo (asN M p))) v) (cp n w).v)

theorem nextWord_def (H x : M.obj) : Step (NextWord M H x) := by
  intro Γ A n w dn dw
  unfold NextWord
  apply Num.pred
  apply numShiftedIndex
  · intro Δ C i p vi vp
    let j := Num.norm vp
    exact (D.pre j.hi vi).and
      (dGoodWord H j.lo.s (vRestrict j.lo.s.v (V.const x)) vi)
  · exact (dn.cp dw).v

theorem nextWord_spec (H x : M.obj) {n w : N M} (e : ExtendsGood M H n (Restrict M (S n).v x))
    (good : Available M H x n w) :
    Pre w (NextWord M H x n w) ∧ Available M H x (S n) (NextWord M H x n w) := by
  let P := fun v p => Pre (hi (asN M p)) v ∧ Available M H x (S (lo (asN M p))) v
  have defn : EnumDef M P := fun i p =>
    (D.pre (Num.norm p).hi i).and
      (dGoodWord H (Num.norm p).lo.s (vRestrict (Num.norm p).lo.s.v (V.const x)) i)
  have b : CodeRange P (cp n w).v := by
    unfold CodeRange P
    rw [asN_v,hi_cp,lo_cp]
    apply e
    rw [restrict_restrict x (nat_sub_of_le (.inr (next n)))]
    exact good
  obtain ⟨v,h,eq⟩ := shifted_index_on_range defn b
  unfold NextWord
  change Pre w (pred (ShiftedIndex P (cp n w).v)) ∧
    Available M H x (S n) (pred (ShiftedIndex P (cp n w).v))
  rw [eq,pred_s]
  have q := h.1
  unfold P at q
  simpa only [asN_v,hi_cp,lo_cp] using q

def CodedBranch (M : Model.{u}) (H x G : M.obj) :=
  Graph (val M G) G ∧
  ∀ n : N M, ∃ w, Available M H x n w ∧
    ∀ j : N M, j < n → val M G j = look w j

/-- The least-child branch, genuinely coded as a function in M,
requires no external choice and no well-foundedness of ambient omega. -/
theorem coded_branch_of_extension_tests (H x : M.obj)
    (root : GoodWord M H 0 M.empty 0)
    (steps : ∀ n : N M, ExtendsGood M H n (Restrict M (S n).v x)) :
    ∃ G, CodedBranch M H x G := by
  let p := iter 0 (NextWord M H x)
  have d : Step (NextWord M H x) := nextWord_def H x
  have hP : Inside p := graph_exists (Num.iter (s:=fun _ => NextWord M H x)
    (Num.const 0) (Num.norm (V.root M))
    (d (Num.norm (V.last _).up) (Num.norm (V.last _))))
  have hp0 : p 0 = 0 := iter_zero _ d
  have hs (n : N M) : p (S n) = NextWord M H x n (p n) := iter_succ _ d n
  have good (n : N M) : Available M H x n (p n) := by
    apply D.ind (r:=fun n => Available M H x n (p n)) _ _ _ n
    · let k := Num.norm (V.root M)
      exact dGoodWord H k (vRestrict k.v (V.const x)) ((FnV.fixed hP).call k)
    · rw [Available,hp0,restrict_zero]
      exact root
    · intro i ih
      rw [hs]
      exact (nextWord_spec H x (steps i) ih).2
  have c : Chain p := ⟨hP,fun n => by rw [(good n).1,(good (S n)).1]; exact next _,
    fun n => by rw [hs]; exact (nextWord_spec H x (steps n) (good n)).1⟩
  have inside : Inside (lim p) := by
    obtain ⟨R,e⟩ := hP.repr
    unfold lim
    rw [e]
    apply graph_exists
    fpure
  obtain ⟨G,g⟩ := inside
  refine ⟨G,?_,fun n => ⟨p n,good n,fun j hj => ?_⟩⟩
  · rw [g.fun_eq]
    exact g
  · rw [g.val_eq,c.readout]
    rwa [(good n).1]

/-- Explicit compact-section inputs still needed: full finite
extension events and closed branch readback in the original event.
No conclusion about how a Borel measure supplies these is assumed in
the definition of a test. -/
def GoodPrefixReadback (M : Model.{u}) (H A : M.obj) :=
  ∀ x, M.mem x (Arrays M M.omega) → ∀ G, CodedBranch M H x G → M.mem x A

theorem full_prefix_cover_of_good_code {Q A : M.obj} (H : M.obj)
    (root : GoodWord M H 0 M.empty 0)
    (full0 : M.mem (Arrays M (0 : N M).v) (read M Q (0 : N M).v))
    (full : ∀ n : N M, M.mem (PrefixTest M H n) (read M Q (S n).v))
    (closed_readback : GoodPrefixReadback M H A) :
    FullPrefixCover M Q A (GoodTestBank M H) := by
  refine ⟨⟨_,goodTestBank_maps H⟩,?_,?_⟩
  · intro n
    rcases casesN n with rfl|⟨k,rfl⟩
    · rw [goodTestBank_read,StoredTest,ite_eq_left rfl]
      exact ⟨fun _ => id,full0⟩
    · rw [goodTestBank_read,storedTest_succ]
      exact ⟨fun z h => ((prefixTest_spec H k z).mp h).1,full k⟩
  · intro x hx hit
    have steps (n : N M) : ExtendsGood M H n (Restrict M (S n).v x) := by
      have e := hit (S n)
      rw [goodTestBank_read,storedTest_succ] at e
      exact ((prefixTest_spec H _ _).mp e).2
    obtain ⟨G,g⟩ := coded_branch_of_extension_tests H x root steps
    exact closed_readback _ hx G g


theorem restrict_append_lower (n : N M) {p y : M.obj} (hp : M.mem p (Arrays M n.v)) :
    Restrict M n.v (Append M n p y) = p := by
  apply M.ext
  intro z
  rw [restrict_graph,((arrays_spec _ _).mp hp).1]
  apply exists_congr
  intro i
  apply and_congr_right
  intro h
  have notEq : i ≠ n.v := fun e => ir n (show M.mem n.v n.v from e ▸ h)
  have inside : M.mem i (S n).v := (succ_mem_iff _ _).mpr (.inr h)
  rw [at_read (append_graph n p y) inside,AppValue,ite_eq_right notEq]

/-- For a fixed retained prefix and one numerical representative word,
the next-degree extension event is full. For a positive compact
section this is the local Fubini plus degree zero-one input, not
the full finite-prefix test or the countable intersection. -/
def LocalFullExtension (M : Model.{u}) (H W : M.obj) (n : N M) :=
  ∀ p, M.mem p (Arrays M n.v) → ∀ w : N M, GoodWord M H n p w →
    Big M W (fun y => ∃ v : N M, Pre w v ∧ GoodWord M H (S n) (Append M n p y) v)

theorem prefixTest_full_of_local {H Q W Q' : M.obj} {n : N M} (ad : AD M)
    (q : Ultra M (Arrays M n.v) Q) (w : Ultra M (Deg M) W)
    (q' : Ultra M (Arrays M (S n).v) Q') (e : ExtendLaw M n Q W Q')
    (localFull : LocalFullExtension M H W n) :
    M.mem (PrefixTest M H n) Q' := by
  have sub : M.sub (PrefixTest M H n) (Arrays M (S n).v) :=
    fun z h => ((prefixTest_spec H _ _).mp h).1
  apply (q'.big_iff sub).mp
  apply (extended_test q w q' e ((V.root M).mem (V.const _))).mpr
  apply q.all
  intro p hp
  let Bad := fun (a : N M) (y : M.obj) => GoodWord M H n p a ∧
    ¬∃ b : N M, Pre a b ∧ GoodWord M H (S n) (Append M n p y) b
  have d : EnumDef M Bad := by
    intro Γ A i y vi vy
    apply (dGoodWord H (Num.const n) (V.const p) vi).and
    apply D.neg
    apply D.exN
    let b := Num.norm (V.last A)
    exact (D.pre vi.up b).and (dGoodWord H (Num.const (S n))
      (vAppend (Num.const n) (V.const p) vy.up) b)
  have small (a : N M) : Big M W (fun y => ¬ Bad a y) := by
    by_cases good : GoodWord M H n p a
    · exact w.mono (localFull p hp a good) fun _ _ h k => k.2 h
    · exact w.all fun _ _ k => good k.1
  apply w.mono (countable_union_avoid w (no_free_omega_of_ad ad) d small)
  intro y hy h
  apply (prefixTest_spec H _ _).mpr ⟨append_mem n hp hy,?_⟩
  intro a good
  rw [restrict_append_lower n hp] at good
  exact Classical.byContradiction (fun no => h a ⟨good,no⟩)

/-- Final uniqueness on actual degree arrays, restricted only by the
two real compact-section inputs: per-word positive extension
fullness and soundness of the closed readback. -/
theorem uniqueness_of_good_prefix_sections (ad : AD M) {R U Q W : M.obj}
    (r : Ultra M (Arrays M M.omega) R) (u : Ultra M (Arrays M M.omega) U)
    (same : InitialLaw M U Q)
    (weights : ∀ n : N M, Ultra M (Arrays M n.v) (read M Q n.v))
    (factors : ∀ n : N M, Ultra M (Deg M) (read M W n.v))
    (product : ∀ n : N M, ExtendLaw M n (read M Q n.v) (read M W n.v) (read M Q (S n).v))
    (codes : ∀ A, M.mem A R → ∃ H, GoodWord M H 0 M.empty 0 ∧ GoodPrefixReadback M H A ∧
      ∀ n : N M, LocalFullExtension M H (read M W n.v) n) : U = R := by
  apply finite_marginal_uniqueness_of_ad_cover ad r u same
  intro A a
  obtain ⟨H,root,readback,localFull⟩ := codes A a
  exact ⟨GoodTestBank M H,full_prefix_cover_of_good_code H root (weights 0).top
    (fun n => prefixTest_full_of_local ad (weights n) (factors n) (weights (S n))
      (product n) (localFull n)) readback⟩

end IU862.Native.Iteration
end
