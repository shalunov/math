import IU311InternalRelocation

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 7600

variable {d f T : M.obj}

def rosterPull (M : Model.{u}) (d a : M.obj) (n : N M) (p U : M.obj) :=
  cut M (Boards M d) (fun x => M.mem (rosterEncode M n p (fixSlots M a x)) U)

theorem vRosterPull {Γ : Type u} {A : Ctx M Γ} {a p U : Γ → M.obj} {n : Γ → N M}
    (ha : V A a) (hn : Num A n) (hp : V A p) (hU : V A U) :
    V A (fun s => rosterPull M d (a s) (n s) (p s) (U s)) := by
  apply vCut (V.const _)
  apply V.mem _ hU.up
  apply vTab hn.v.up
  exact (vFix ha.up.up (V.last A).up).rd (hp.up.up.rd (V.last A.up))

theorem rosterPull_iff {a p U x : M.obj} {n : N M} (hx : ArrayOn M d x) :
    M.mem x (rosterPull M d a n p U) ↔ M.mem (rosterEncode M n p (fixSlots M a x)) U := by
  unfold rosterPull rosterEncode
  have de : D (base M) (fun x => M.mem
      (tab M n.v (fun i => read M (fixSlots M a x) (read M p i))) U) :=
    (vTab (V.const n.v) ((vFix (V.const a) (V.root M).up).rd ((V.const p).rd (V.last (base M))))).mem (V.const U)
  exact (mem_cut _ de _).trans (and_iff_right ((mem_boards _ _).mpr hx))

theorem read_roster_pull {a p x : M.obj} {n : N M} (h : FiniteRoster M a n p) {i : M.obj}
    (hi : M.mem i n.v) :
    read M (rosterEncode M n p (fixSlots M a x)) i = read M x (read M p i) := by
  rw [(rosterEncode_spec _).2 i hi,read_fixed _ _ _ ((h.range _).mpr ⟨i,hi,rfl⟩)]

theorem rosterPull_open {a p U : M.obj} {n : N M} (ha : Small M a) (ad : M.sub a d)
    (h : FiniteRoster M a n p) (o : OpenRel M n.v M.empty U) :
    OpenRel M d M.empty (rosterPull M d a n p U) := by
  intro x hx hU
  let encode (z : M.obj) := rosterEncode M n p (fixSlots M a z)
  have arr (z : M.obj) (hz : ArrayOn M d z) : ArrayOn M n.v (encode z) :=
    rosterEncode_array h (restrict_array ad hz)
  obtain ⟨b,_,bn,l,inside⟩ := o _ ⟨arr _ hx.1,empty_sub _⟩ ((rosterPull_iff hx.1).mp hU)
  refine ⟨a,ha,ad,l,fun y hy c => (rosterPull_iff hy.1).mpr ?_⟩
  apply inside _ ⟨arr _ hy.1,empty_sub _⟩
  intro i hi j hj
  change M.mem j.v (read M (encode x) i) ↔ M.mem j.v (read M (encode y) i)
  unfold encode
  rw [read_roster_pull h (bn _ hi),read_roster_pull h (bn _ hi)]
  exact c _ ((h.range _).mpr ⟨i,bn _ hi,rfl⟩) j hj

theorem rosterPull_dense {a p U : M.obj} {n : N M} (ad : M.sub a d)
    (h : FiniteRoster M a n p) (g : DenseRel M n.v M.empty U) :
    DenseRel M d M.empty (rosterPull M d a n p U) := by
  intro x hx s hs sd width
  let ec := rosterEncode M n p (fixSlots M a x)
  have arr : ArrayOn M n.v ec := rosterEncode_array h (restrict_array ad hx.1)
  obtain ⟨u,hu,cy,pass⟩ := g _ ⟨arr,empty_sub _⟩ n.v (small_nat n) (fun _ z => z) width
  let ac := rosterDecode M a n p u
  have acA := rosterDecode_array h hu.1
  let b := finiteComplement M d a
  have sp : Split M d a b := complement_splits ad
  let y := glue M d a ac (fixSlots M b x)
  have hy := sp.fits acA (restrict_array sp.right hx.1)
  refine ⟨y,hy,?_,(rosterPull_iff hy.1).mpr ?_⟩
  · intro i hi k hk
    rcases (sp.1 _).mp (sd _ hi) with ai|bi
    · have ti := rosterIndex_exact h ai
      have e := cy (rosterIndex M n p i) ti.1 k hk
      change M.mem k.v (read M (rosterEncode M n p (fixSlots M a x)) (rosterIndex M n p i)) ↔ _ at e
      rw [read_roster_pull h ti.1,ti.2] at e
      change _ ↔ M.mem k.v (read M (glue M d a ac (fixSlots M b x)) i)
      rwa [read_glue_left sp _ _ _ ai,(rosterDecode_spec u).2 _ ai]
    · change _ ↔ M.mem k.v (read M (glue M d a ac (fixSlots M b x)) i)
      rw [read_glue_right sp _ _ _ bi,read_fixed _ _ _ bi]
  · change M.mem (rosterEncode M n p (fixSlots M a (glue M d a ac (fixSlots M b x)))) U
    rwa [fixed_glue_left sp acA,roster_encode_decode h hu.1]

def rosterTest (M : Model.{u}) (d f T : M.obj) (m w j : N M) :=
  let n := S m
  let a := finitePart M d f n w
  let p := finiteSpool M d f n w
  if Small M a ∧ FiniteRoster M a n p then
    rosterPull M d a n p (read M T (cp m j).v)
  else Boards M d

theorem rosterTest_def {Γ : Type u} {A : Ctx M Γ} {m w j : Γ → N M}
    (hm : Num A m) (hw : Num A w) (hj : Num A j) :
    V A (fun t => rosterTest M d f T (m t) (w t) (j t)) := by
  unfold rosterTest
  let n := hm.s
  let a := vFinitePart (d:=d) (f:=f) n hw
  let p := vFiniteSpool (d:=d) (f:=f) n hw
  refine V.ite ((dSmall a).and (dFiniteRoster a n p))
    (vRosterPull a n p ((V.const T).rd (hm.cp hj).v)) (V.const _)

theorem rosterTest_open_dense (ok : ∀ m j : N M,
    OpenRel M (S m).v M.empty (read M T (cp m j).v) ∧ DenseRel M (S m).v M.empty (read M T (cp m j).v))
    (m w j : N M) :
    OpenRel M d M.empty (rosterTest M d f T m w j) ∧ DenseRel M d M.empty (rosterTest M d f T m w j) := by
  dsimp only [rosterTest]
  split
  next e =>
    have s := finitePart_subset (d:=d) (f:=f) (S m) w
    exact ⟨rosterPull_open e.1 s e.2 (ok m j).1,rosterPull_dense s e.2 (ok m j).2⟩
  next _ =>
    exact ⟨boards_open _,boards_dense _⟩

theorem rosterTest_recovers {a p x : M.obj} {m : N M}
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (ha : Small M a) (ad : M.sub a d) (h : FiniteRoster M a (S m) p) (hx : ArrayOn M d x) (j : N M)
    (hit : M.mem x (rosterTest M d f T m (slotRosterWord M f p (S m)) j)) :
    M.mem (rosterEncode M (S m) p (fixSlots M a x)) (read M T (cp m j).v) := by
  obtain ⟨a',p'⟩ := finite_word_readback fi fn' ad h
  dsimp only [rosterTest] at hit
  rw [a',p',ite_eq_left (show Small M a ∧ FiniteRoster M a (S m) p from ⟨ha,h⟩)] at hit
  exact (rosterPull_iff hx).mp hit

/-- A generic actual numbered board passes one arbitrary internal
bank of finite-tuple open dense tests on every ordered finite subboard. -/
theorem all_ordered_rosters_generic (fi : Injects M d f)
    (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (ok : ∀ m j : N M,
      OpenRel M (S m).v M.empty (read M T (cp m j).v) ∧ DenseRel M (S m).v M.empty (read M T (cp m j).v)) :
    Residual M d M.empty (fun x => ∀ (a p : M.obj) (m j : N M), Small M a → M.sub a d →
      FiniteRoster M a (S m) p → M.mem (rosterEncode M (S m) p (fixSlots M a x)) (read M T (cp m j).v)) := by
  let fn (t : M.obj) := rosterTest M d f T (lo (asN M t)) (lo (hi (asN M t))) (hi (hi (asN M t)))
  let k := Num.norm (V.root M)
  obtain ⟨G,hg,eg⟩ := map_exists M.omega (f:=fn) (rosterTest_def k.lo k.hi.lo k.hi.hi)
  refine ⟨G,⟨hg,fun i => ?_⟩,fun x hx h a p m j small sub r => ?_⟩
  · rw [eg _ i.ok]
    unfold fn
    rw [asN_v]
    exact rosterTest_open_dense ok _ _ _
  · let w := slotRosterWord M f p (S m)
    have yes := h (cp m (cp w j))
    rw [eg _ (cp m (cp w j)).ok] at yes
    unfold fn at yes
    rw [asN_v,lo_cp,hi_cp,lo_cp,hi_cp] at yes
    exact rosterTest_recovers fi fn' small sub r hx.1 j yes

end IU311Internal

#print axioms IU311Internal.all_ordered_rosters_generic
