import IU311InternalRawBoardTable

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 4900

structure FiniteRoster (M : Model.{u}) (a : M.obj) (n : N M) (p : M.obj) : Prop where
  on : On M n.v p
  inj : Injects M n.v p
  range : ∀ x, M.mem x a ↔ ∃ i, M.mem i n.v ∧ read M p i = x

theorem dFiniteRoster {Γ : Type u} {A : Ctx M Γ} {a p : Γ → M.obj} {n : Γ → N M}
    (ha : V A a) (hn : Num A n) (hp : V A p) : D A (fun t => FiniteRoster M (a t) (n t) (p t)) := by
  have r : D A (fun t => ∀ x, M.mem x (a t) ↔ ∃ i, M.mem i (n t).v ∧ read M (p t) i = x) := by
    apply D.all
    apply D.iff ((V.last A).mem ha.up)
    apply D.ex
    apply D.and ((V.last A.up).mem hn.v.up.up)
    exact (hp.up.up.rd (V.last A.up)).eq (V.last A).up
  have inj : D A (fun t => Injects M (n t).v (p t)) := by
    unfold Injects
    apply D.all
    apply D.all
    apply D.imp ((V.last A).up.mem hn.v.up.up)
    apply D.imp ((V.last A.up).mem hn.v.up.up)
    exact ((hp.up.up.rd (V.last A).up).eq (hp.up.up.rd (V.last A.up))).imp
      ((V.last A).up.eq (V.last A.up))
  exact ((dOn hn.v hp).and (inj.and r)).congr fun _ => ⟨
    fun ⟨o,i,r⟩ => ⟨o,i,r⟩,fun h => ⟨h.on,h.inj,h.range⟩⟩

/-- Every internally finite set has an actual full initial-segment
enumeration with no holes, including in nonstandard models. -/
theorem finite_roster {a : M.obj} (ha : Small M a) :
    ∃ n : N M, ∃ p, FiniteRoster M a n p := by
  apply ha.induct (P:=fun s => ∃ n : N M, ∃ p, FiniteRoster M s n p)
  · apply D.exN
    apply D.ex
    exact dFiniteRoster (V.root M).up.up ((Num.norm (V.last (base M))).up) (V.last _)
  · refine ⟨0,M.empty,?_,?_,?_⟩
    · intro t
      exact ⟨fun h => (M.empty_spec t h).elim,fun ⟨i,h,_⟩ => (M.empty_spec i h).elim⟩
    · exact fun i _ h => (M.empty_spec i h).elim
    · intro x
      exact ⟨fun h => (M.empty_spec x h).elim,fun ⟨i,h,_⟩ => (M.empty_spec i h).elim⟩
  intro s _ ex x _ fresh
  obtain ⟨n,p,h⟩ := ex
  let nextval (i : M.obj) := if i = n.v then x else read M p i
  have hv : V (base M) nextval := by
    unfold nextval
    exact V.ite ((V.root M).eq (V.const _)) (V.const _) ((V.const _).rd (V.root M))
  obtain ⟨q,hq,rq⟩ := map_exists (S n).v hv
  have new : read M q n.v = x := by
    rw [rq _ ((mem_succ _ _).mpr (.inr rfl))]
    exact ite_eq_left rfl
  have previous (i : M.obj) (hi : M.mem i n.v) : read M q i = read M p i := by
    rw [rq _ ((mem_succ _ _).mpr (.inl hi))]
    have e : i ≠ n.v := fun eq => no_self M n.v (eq ▸ hi)
    change (if i = n.v then x else read M p i) = read M p i
    rw [ite_eq_right e]
  refine ⟨S n,q,hq,?_,?_⟩
  · intro i j hi hj he
    rcases (mem_succ _ _).mp hi with a | rfl <;> rcases (mem_succ _ _).mp hj with b | rfl
    · exact h.inj _ _ a b ((previous i a).symm.trans (he.trans (previous j b)))
    · exact (fresh ((h.range x).mpr ⟨i,a,(previous i a).symm.trans (he.trans new)⟩)).elim
    · exact (fresh ((h.range x).mpr ⟨j,b,(previous j b).symm.trans (he.symm.trans new)⟩)).elim
    · rfl
  · intro y
    rw [adjoin_iff]
    constructor
    · rintro (ys|rfl)
      · obtain ⟨i,hi,e⟩ := (h.range _).mp ys
        exact ⟨i,(mem_succ _ _).mpr (.inl hi),(previous i hi).trans e⟩
      · exact ⟨n.v,(mem_succ _ _).mpr (.inr rfl),new⟩
    · rintro ⟨i,hi,eq⟩
      rcases (mem_succ _ _).mp hi with hp|rfl
      · exact .inl ((h.range _).mpr ⟨i,hp,(previous i hp).symm.trans eq⟩)
      · exact .inr (eq.symm.trans new)

def slotInverse (M : Model.{u}) (d f : M.obj) (k : N M) :=
  pick M.empty (fun x => M.mem x d ∧ read M f x = k.v)

theorem slotInverse_value {d f x : M.obj} (fi : Injects M d f) (hx : M.mem x d)
    (hn : M.mem (read M f x) M.omega) :
    slotInverse M d f (asN M (read M f x)) = x := by
  have eq : (asN M (read M f x)).v = read M f x :=
    congrArg N.v (asN_v (⟨_,hn⟩ : N M))
  unfold slotInverse
  rw [eq]
  exact pick_spec ⟨hx,rfl⟩ (fun z h => fi _ _ h.1 hx h.2)

def slotRosterWord (M : Model.{u}) (f p : M.obj) (n : N M) :=
  IU823FO.tab n (fun i => asN M (read M f (read M p i.v)))

theorem slotRosterWord_at (f p : M.obj) {n i : N M} (hi : i < n) :
    look (slotRosterWord M f p n) i = asN M (read M f (read M p i.v)) := by
  have ins : Inside (fun i => asN M (read M f (read M p i.v))) := graph_exists
    (Num.norm ((V.const f).rd ((V.const p).rd (Num.norm (V.root M)).v)))
  exact look_tab ins hi

/-- Every finite part of an internally numbered board is recognized
by a literal single internal natural word coding its exact positions. -/
theorem finite_slots_have_word {d f s : M.obj} (fi : Injects M d f)
    (toN : ∀ x, M.mem x d → M.mem (read M f x) M.omega)
    (hs : Small M s) (sub : M.sub s d) :
    ∃ w : N M, ∀ x, M.mem x s ↔
      ∃ i, i < lo w ∧ slotInverse M d f (look w i) = x := by
  obtain ⟨n,p,h⟩ := finite_roster hs
  let w := slotRosterWord M f p n
  have len : lo w = n := lo_tab _ _
  have actual (i : N M) (hi : i < n) :
      slotInverse M d f (look w i) = read M p i.v := by
    have known : M.mem (read M p i.v) d := sub _ ((h.range _).mpr ⟨i.v,hi,rfl⟩)
    rw [show look w i = asN M (read M f (read M p i.v)) from slotRosterWord_at f p hi]
    exact slotInverse_value fi known (toN _ known)
  refine ⟨w,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨i,hi,eq⟩ := (h.range x).mp hx
    let ii : N M := ⟨i,bounded_nat n _ hi⟩
    rw [len]
    exact ⟨ii,hi,(actual ii hi).trans eq⟩
  · rintro ⟨i,hi,eq⟩
    rw [len] at hi
    exact (h.range _).mpr ⟨i.v,hi,(actual i hi).symm.trans eq⟩

end IU311Internal

#print axioms IU311Internal.finite_roster
#print axioms IU311Internal.finite_slots_have_word


open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {a p : M.obj} {n : N M}

def rosterIndex (M : Model.{u}) (n : N M) (p x : M.obj) :=
  pick M.empty (fun i => M.mem i n.v ∧ read M p i = x)

theorem rosterIndex_exact (h : FiniteRoster M a n p) {x : M.obj} (hx : M.mem x a) :
    M.mem (rosterIndex M n p x) n.v ∧ read M p (rosterIndex M n p x) = x := by
  obtain ⟨i,hi,v⟩ := (h.range x).mp hx
  have e : rosterIndex M n p x = i :=
    pick_spec ⟨hi,v⟩ fun j hj => h.inj _ _ hj.1 hi (hj.2.trans v.symm)
  rw [e]
  exact ⟨hi,v⟩

theorem rosterIndex_back (h : FiniteRoster M a n p) {i : M.obj} (hi : M.mem i n.v) :
    rosterIndex M n p (read M p i) = i :=
  pick_spec ⟨hi,rfl⟩ fun _j hj => h.inj _ _ hj.1 hi hj.2

def rosterEncode (M : Model.{u}) (n : N M) (p x : M.obj) :=
  tab M n.v (fun i => read M x (read M p i))
def rosterDecode (M : Model.{u}) (a : M.obj) (n : N M) (p y : M.obj) :=
  tab M a (fun i => read M y (rosterIndex M n p i))

theorem rosterEncode_spec (x : M.obj) :
    On M n.v (rosterEncode M n p x) ∧
      ∀ i, M.mem i n.v → read M (rosterEncode M n p x) i = read M x (read M p i) :=
  tab_spec _ (by obj311)
theorem rosterDecode_spec (y : M.obj) :
    On M a (rosterDecode M a n p y) ∧
      ∀ i, M.mem i a → read M (rosterDecode M a n p y) i = read M y (rosterIndex M n p i) := by
  apply tab_spec
  apply (V.const y).rd
  unfold rosterIndex
  apply V.pick (V.const _)
  obj311

theorem rosterEncode_array (h : FiniteRoster M a n p) {x : M.obj} (hx : ArrayOn M a x) :
    ArrayOn M n.v (rosterEncode M n p x) := by
  refine ⟨(rosterEncode_spec x).1,fun i hi => ?_⟩
  rw [(rosterEncode_spec x).2 i hi]
  exact hx.2 _ ((h.range _).mpr ⟨i,hi,rfl⟩)
theorem rosterDecode_array (h : FiniteRoster M a n p) {y : M.obj} (hy : ArrayOn M n.v y) :
    ArrayOn M a (rosterDecode M a n p y) := by
  refine ⟨(rosterDecode_spec y).1,fun i hi => ?_⟩
  rw [(rosterDecode_spec y).2 i hi]
  exact hy.2 _ (rosterIndex_exact h hi).1

theorem roster_decode_encode (h : FiniteRoster M a n p) {x : M.obj} (hx : ArrayOn M a x) :
    rosterDecode M a n p (rosterEncode M n p x) = x := by
  apply On.ext (rosterDecode_spec _).1 hx.1
  intro i hi
  rw [(rosterDecode_spec _).2 i hi,(rosterEncode_spec x).2 _ (rosterIndex_exact h hi).1,
    (rosterIndex_exact h hi).2]

theorem roster_encode_decode (h : FiniteRoster M a n p) {y : M.obj} (hy : ArrayOn M n.v y) :
    rosterEncode M n p (rosterDecode M a n p y) = y := by
  apply On.ext (rosterEncode_spec _).1 hy.1
  intro i hi
  rw [(rosterEncode_spec _).2 i hi,(rosterDecode_spec y).2 _ ((h.range _).mpr ⟨i,hi,rfl⟩),
    rosterIndex_back h hi]

theorem vRosterDecode {Γ : Type u} {A : Ctx M Γ} {y : Γ → M.obj} (hy : V A y) :
    V A (fun t => rosterDecode M a n p (y t)) := by
  unfold rosterDecode
  apply vTab (V.const _)
  apply hy.up.rd
  unfold rosterIndex
  apply V.pick (V.const _)
  obj311

def rosterOpen (M : Model.{u}) (a : M.obj) (n : N M) (p U : M.obj) :=
  cut M (Boards M n.v) (fun y => M.mem (rosterDecode M a n p y) U)

theorem rosterOpen_iff {U y : M.obj} (hy : ArrayOn M n.v y) :
    M.mem y (rosterOpen M a n p U) ↔ M.mem (rosterDecode M a n p y) U :=
  (mem_cut _ ((vRosterDecode (V.root M)).mem (V.const U)) _).trans
    (and_iff_right ((mem_boards _ _).mpr hy))

theorem vRosterOpen {Γ : Type u} {A : Ctx M Γ} {U : Γ → M.obj} (hU : V A U) :
    V A (fun t => rosterOpen M a n p (U t)) :=
  vCut (V.const _) ((vRosterDecode (V.last A)).mem hU.up)

theorem rosterOpen_isOpen (h : FiniteRoster M a n p) {U : M.obj} (ho : OpenRel M a M.empty U) :
    OpenRel M n.v M.empty (rosterOpen M a n p U) := by
  intro y hy e
  have ay := rosterDecode_array h hy.1
  obtain ⟨s,_,sa,l,step⟩ := ho _ ⟨ay,empty_sub _⟩ ((rosterOpen_iff hy.1).mp e)
  refine ⟨n.v,small_nat n,fun _ h => h,l,fun z hz eq => (rosterOpen_iff hz.1).mpr (step _
    ⟨rosterDecode_array h hz.1,empty_sub _⟩ ?_)⟩
  intro i hi j hj
  rw [(rosterDecode_spec y).2 i (sa _ hi),(rosterDecode_spec z).2 i (sa _ hi)]
  exact eq _ (rosterIndex_exact h (sa _ hi)).1 j hj

theorem rosterOpen_isDense (ha : Small M a) (h : FiniteRoster M a n p) {U : M.obj}
    (hd : DenseRel M a M.empty U) : DenseRel M n.v M.empty (rosterOpen M a n p U) := by
  intro y hy s _ sn l
  have ay := rosterDecode_array h hy.1
  obtain ⟨z,hz,cut,uz⟩ := hd _ ⟨ay,empty_sub _⟩ a ha (fun _ h => h) l
  have ez := rosterEncode_array h hz.1
  refine ⟨_,⟨ez,empty_sub _⟩,?_,(rosterOpen_iff ez).mpr ?_⟩
  · intro i hi j hj
    have rr := cut (read M p i) ((h.range _).mpr ⟨i,sn _ hi,rfl⟩) j hj
    rw [(rosterDecode_spec y).2 _ ((h.range _).mpr ⟨i,sn _ hi,rfl⟩),rosterIndex_back h (sn _ hi)] at rr
    rwa [(rosterEncode_spec z).2 i (sn _ hi)]
  · rwa [roster_decode_encode h hz.1]

/-- An actual finite slot roster transports the residual tests as a
whole internal bank. All positions, including any nonstandard
internally finite arity, are preserved by literal graph readback. -/
theorem relabel_finite_residual (ha : Small M a) (h : FiniteRoster M a n p) {Q : M.obj → Prop}
    (res : Residual M a M.empty Q) :
    Residual M n.v M.empty (fun y => Q (rosterDecode M a n p y)) := by
  obtain ⟨G,hG,pass⟩ := res
  obtain ⟨H,hH,e⟩ := map_exists M.omega (f:=fun i => rosterOpen M a n p (read M G i))
    (vRosterOpen ((V.const G).rd (V.root M)))
  refine ⟨H,⟨hH,fun i => ?_⟩,fun y hy yes => ?_⟩
  · rw [e _ i.ok]
    exact ⟨rosterOpen_isOpen h (hG.2 i).1,rosterOpen_isDense ha h (hG.2 i).2⟩
  · apply pass _ ⟨rosterDecode_array h hy.1,empty_sub _⟩
    intro i
    have hp := yes i
    rw [e _ i.ok] at hp
    exact (rosterOpen_iff hy.1).mp hp

end IU311Internal

#print axioms IU311Internal.relabel_finite_residual
