import IU311InternalCodedBase

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200

def finitePart (M : Model.{u}) (d f : M.obj) (n w : N M) :=
  cut M d (fun x => ∃ i : N M, i < n ∧ slotInverse M d f (look w i) = x)

def finiteComplement (M : Model.{u}) (d a : M.obj) :=
  cut M d (fun x => ¬ M.mem x a)

def finiteSpool (M : Model.{u}) (d f : M.obj) (n w : N M) :=
  tab M n.v (fun i => slotInverse M d f (look w (asN M i)))

variable {Γ : Type u} {A : Ctx M Γ} {d f G : M.obj}
theorem vFinitePart {n w : Γ → N M} (hn : Num A n) (hw : Num A w) :
    V A (fun t => finitePart M d f (n t) (w t)) := by
  unfold finitePart
  apply vCut (V.const d)
  apply D.exN
  let i := Num.norm (V.last A.up)
  exact (i.lt hn.up.up).and ((vSlotInverse (hw.up.up.look i)).eq (V.last A).up)

theorem vFiniteComplement {a : Γ → M.obj} (ha : V A a) :
    V A (fun t => finiteComplement M d (a t)) :=
  vCut (V.const d) (D.neg ((V.last A).mem ha.up))

theorem vFiniteSpool {n w : Γ → N M} (hn : Num A n) (hw : Num A w) :
    V A (fun t => finiteSpool M d f (n t) (w t)) :=
  vTab hn.v (vSlotInverse (hw.up.look (Num.norm (V.last A))))

theorem mem_finitePart (n w : N M) (x : M.obj) :
    M.mem x (finitePart M d f n w) ↔
      M.mem x d ∧ ∃ i : N M, i < n ∧ slotInverse M d f (look w i) = x := by
  unfold finitePart
  apply mem_cut
  apply D.exN
  let i := Num.norm (V.last (base M))
  exact (i.lt (Num.const n)).and ((vSlotInverse ((Num.const w).look i)).eq (V.root M).up)

theorem mem_finiteComplement (a x : M.obj) :
    M.mem x (finiteComplement M d a) ↔ M.mem x d ∧ ¬ M.mem x a :=
  mem_cut _ (D.neg ((V.root M).mem (V.const a))) _

theorem finiteSpool_read (n w i : N M) (hi : i < n) :
    read M (finiteSpool M d f n w) i.v = slotInverse M d f (look w i) := by
  have h := (tab_spec n.v (vSlotInverse (d:=d) (f:=f) ((Num.const w).look (Num.norm (V.root M))))).2 i.v hi
  rwa [asN_v] at h

theorem finitePart_subset (n w : N M) : M.sub (finitePart M d f n w) d :=
  fun _ h => ((mem_finitePart n w _).mp h).1

theorem complement_splits {a : M.obj} (ad : M.sub a d) :
    Split M d a (finiteComplement M d a) := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i ha hb => ((mem_finiteComplement a i).mp hb).2 ha⟩
  · intro hd
    by_cases ha : M.mem i a
    · exact .inl ha
    · exact .inr ((mem_finiteComplement a i).mpr ⟨hd,ha⟩)
  · exact fun h => h.elim (ad i) (fun e => ((mem_finiteComplement a i).mp e).1)

theorem vCodedPatch {b : Γ → M.obj} {code : Γ → N M}
    (hb : V A b) (hc : Num A code) :
    V A (fun t => codedPatch M (b t) f (code t)) := by
  unfold codedPatch
  apply vCut (vBoards hb)
  unfold CodedCylinder
  apply D.allN
  let i := Num.norm (V.last A.up)
  let k := hc.up.up.look i
  let sl : V A.up.up (fun t => slotInverse M (b t.1.1) f (lo (look (code t.1.1) (asN M t.2)))) := by
    unfold slotInverse
    apply V.pick (V.const _)
    exact ((V.last _).mem hb.up.up.up).and (((V.const f).rd (V.last _)).eq k.lo.v.up)
  exact (i.lt hc.up.up.lo).imp ((sl.mem hb.up.up).and
    (((V.const f).rd sl).eq k.lo.v |>.and (IU821FO.inCylD (RV.view ((V.last A).up.rd sl)) k.hi)))

theorem vProjection {d' a b B U : Γ → M.obj} (hd : V A d') (ha : V A a)
    (hb : V A b) (hB : V A B) (hU : V A U) :
    V A (fun t => projSet M (d' t) (a t) (b t) (B t) (U t)) := by
  apply vCut (vBoards ha)
  apply D.ex
  apply D.and (dArray hb.up.up (V.last _))
  apply D.and ((V.last _).mem hB.up.up)
  exact (vGlue hd.up.up ha.up.up (V.last A).up (V.last _)).mem hU.up.up

theorem vRosterOpenAll {n : Γ → N M} {a p U : Γ → M.obj} (hn : Num A n) (ha : V A a)
    (hp : V A p) (hU : V A U) :
    V A (fun t => rosterOpen M (a t) (n t) (p t) (U t)) := by
  apply vCut (vBoards hn.v)
  apply V.mem _ hU.up
  unfold rosterDecode
  apply vTab ha.up
  apply (V.last A).up.rd
  unfold rosterIndex
  apply V.pick (V.const _)
  exact ((V.last _).mem hn.v.up.up.up).and
    ((hp.up.up.up.rd (V.last _)).eq (V.last A.up).up)

theorem boards_open (a : M.obj) : OpenRel M a M.empty (Boards M a) := by
  intro x hx _
  exact ⟨M.empty,small_empty _,empty_sub _,0,fun y hy _ => (mem_boards _ _).mpr hy.1⟩

theorem boards_dense (a : M.obj) : DenseRel M a M.empty (Boards M a) := by
  intro x hx _ _ _ _
  exact ⟨x,hx,(fun _ _ _ _ => Iff.rfl),(mem_boards _ _).mpr hx.1⟩

def projectionTest (M : Model.{u}) (d f G : M.obj) (m w j k : N M) :=
  let n := S m
  let a := finitePart M d f n w
  let b := finiteComplement M d a
  let p := finiteSpool M d f n w
  let P := codedPatch M b f k
  if Small M a ∧ FiniteRoster M a n p ∧ Patch M b M.empty P then
    rosterOpen M a n p (projSet M d a b P (read M G j.v))
  else Boards M n.v

theorem vProjectionTest {m w j k : Γ → N M}
    (hm : Num A m) (hw : Num A w) (hj : Num A j) (hk : Num A k) :
    V A (fun t => projectionTest M d f G (m t) (w t) (j t) (k t)) := by
  unfold projectionTest
  let n := hm.s
  let a := vFinitePart (d:=d) (f:=f) n hw
  let b := vFiniteComplement (d:=d) a
  let p := vFiniteSpool (d:=d) (f:=f) n hw
  let P := vCodedPatch (f:=f) b hk
  let U := (V.const G).rd hj.v
  have hp : D A (fun t => Patch M (finiteComplement M d (finitePart M d f (S (m t)) (w t)))
      M.empty (codedPatch M (finiteComplement M d (finitePart M d f (S (m t)) (w t))) f (k t))) :=
    (dOpen b (V.const _) P).and
      (.ex ((dFits b.up (V.const _) (V.last _)).and ((V.last _).mem P.up)))
  exact V.ite ((dSmall a).and ((dFiniteRoster a n p).and hp))
    (vRosterOpenAll n a p (vProjection (V.const d) a b P U)) (vBoards n.v)

theorem projectionTest_open_dense (hG : Tests M d M.empty G) (m w j k : N M) :
    OpenRel M (S m).v M.empty (projectionTest M d f G m w j k) ∧
    DenseRel M (S m).v M.empty (projectionTest M d f G m w j k) := by
  dsimp only [projectionTest]
  split
  next h =>
    obtain ⟨s,r,p⟩ := h
    have hsplit := complement_splits (d:=d) (finitePart_subset (d:=d) (f:=f) (S m) w)
    exact ⟨rosterOpen_isOpen r (proj_open hsplit (hG.2 j).1 _),
      rosterOpen_isDense s r (proj_dense hsplit (hG.2 j).2 p)⟩
  next _ =>
    exact ⟨boards_open _,boards_dense _⟩


theorem finite_word_readback {a p : M.obj} {n : N M}
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (ad : M.sub a d) (h : FiniteRoster M a n p) :
    finitePart M d f n (slotRosterWord M f p n) = a ∧
      finiteSpool M d f n (slotRosterWord M f p n) = p := by
  let w := slotRosterWord M f p n
  have eq (i : N M) (hi : i < n) : slotInverse M d f (look w i) = read M p i.v := by
    have mem := ad _ ((h.range _).mpr ⟨i.v,hi,rfl⟩)
    rw [show look w i = asN M (read M f (read M p i.v)) from slotRosterWord_at f p hi]
    exact slotInverse_value fi mem (fn' _ mem)
  constructor
  · apply M.ext
    intro z
    rw [mem_finitePart]
    constructor
    · rintro ⟨_,i,hi,e⟩
      exact (h.range z).mpr ⟨i.v,hi,(eq i hi).symm.trans e⟩
    · intro hz
      obtain ⟨i,hi,e⟩ := (h.range z).mp hz
      let k : N M := ⟨i,bounded_nat n _ hi⟩
      exact ⟨ad _ hz,k,hi,(eq k hi).trans e⟩
  · have hrs := (tab_spec n.v (vSlotInverse (d:=d) (f:=f) ((Num.const w).look (Num.norm (V.root M))))).1
    apply On.ext hrs h.on
    intro i hi
    let k : N M := ⟨i,bounded_nat n _ hi⟩
    exact (finiteSpool_read (d:=d) (f:=f) n w k hi).trans (eq k hi)

def projectionTable (M : Model.{u}) (d f G : M.obj) :=
  tab M M.omega fun code =>
    let k := asN M code
    projectionTest M d f G (lo k) (lo (hi k)) (lo (hi (hi k))) (hi (hi (hi k)))

theorem projectionTable_read (m w j k : N M) :
    read M (projectionTable M d f G) (cp m (cp w (cp j k))).v = projectionTest M d f G m w j k := by
  let c := Num.norm (V.root M)
  have e := (tab_spec M.omega (vProjectionTest (d:=d) (f:=f) (G:=G)
    c.lo c.hi.lo c.hi.hi.lo c.hi.hi.hi)).2 _ (cp m (cp w (cp j k))).ok
  rwa [asN_v,lo_cp,hi_cp,lo_cp,hi_cp,lo_cp,hi_cp] at e

theorem projectionTable_open_dense (hG : Tests M d M.empty G) (m h : N M) :
    OpenRel M (S m).v M.empty (read M (projectionTable M d f G) (cp m h).v) ∧
    DenseRel M (S m).v M.empty (read M (projectionTable M d f G) (cp m h).v) := by
  let c := Num.norm (V.root M)
  have e := (tab_spec M.omega (vProjectionTest (d:=d) (f:=f) (G:=G)
    c.lo c.hi.lo c.hi.hi.lo c.hi.hi.hi)).2 _ (cp m h).ok
  rw [asN_v,lo_cp,hi_cp] at e
  change read M (projectionTable M d f G) (cp m h).v = _ at e
  rw [e]
  exact projectionTest_open_dense hG _ _ _ _

theorem projectionTest_recovers {a p x : M.obj} {m : N M}
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (ha : Small M a) (ad : M.sub a d) (h : FiniteRoster M a (S m) p)
    (hx : ArrayOn M a x) (j k : N M) (hp : Patch M (finiteComplement M d a) M.empty
      (codedPatch M (finiteComplement M d a) f k))
    (pass : M.mem (rosterEncode M (S m) p x)
      (projectionTest M d f G m (slotRosterWord M f p (S m)) j k)) :
    M.mem x (projSet M d a (finiteComplement M d a)
      (codedPatch M (finiteComplement M d a) f k) (read M G j.v)) := by
  obtain ⟨ea,ep⟩ := finite_word_readback fi fn' ad h
  unfold projectionTest at pass
  dsimp only at pass
  rw [ea,ep,ite_eq_left (show Small M a ∧ FiniteRoster M a (S m) p ∧
    Patch M (finiteComplement M d a) M.empty (codedPatch M (finiteComplement M d a) f k)
      from ⟨ha,h,hp⟩)] at pass
  have e := (rosterOpen_iff (rosterEncode_array h hx)).mp pass
  rwa [roster_decode_encode h hx] at e

/-- Literal section density from the full countable family of canonically
coded projections. Every finite tail box is met on the actual carrier. -/
theorem density_of_all_projections {a x U : M.obj}
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (ad : M.sub a d) (hx : ArrayOn M a x)
    (hpass : ∀ k : N M, Patch M (finiteComplement M d a) M.empty
      (codedPatch M (finiteComplement M d a) f k) →
      M.mem x (projSet M d a (finiteComplement M d a)
        (codedPatch M (finiteComplement M d a) f k) U)) :
    DenseRel M (finiteComplement M d a) M.empty (tailSet M d a (finiteComplement M d a) x U) := by
  let b := finiteComplement M d a
  have hs := complement_splits ad
  have fb : Injects M b f := fun i j hi hj => fi i j (hs.right _ hi) (hs.right _ hj)
  have nb : ∀ i, M.mem i b → M.mem (read M f i) M.omega := fun i hi => fn' i (hs.right _ hi)
  intro y hy s small sb n
  let Bx := cut M (Boards M b) fun z => cylinder M s n y z
  have spec (z) (hz : ArrayOn M b z) : M.mem z Bx ↔ cylinder M s n y z :=
    (mem_cut _ (dCyl (V.const s) (Num.const n) (V.const y) (V.root M)) _).trans
      (and_iff_right ((mem_boards _ _).mpr hz))
  have patch : Patch M b M.empty Bx := by
    refine ⟨fun z hz e => ⟨s,small,sb,n,fun z' hz' cy => (spec _ hz'.1).mpr ?_⟩,
      y,hy,(spec _ hy.1).mpr (fun _ _ _ _ => Iff.rfl)⟩
    exact fun i hi j hj => ((spec _ hz.1).mp e i hi j hj).trans (cy i hi j hj)
  obtain ⟨k,hk,ck⟩ := codedPatch_refines fb nb patch
  obtain ⟨z,hz,hv,hg⟩ := (proj_iff hx _ _ _ _).mp (hpass k hk)
  have fit : Fits M b M.empty z := ⟨hz,empty_sub _⟩
  exact ⟨z,fit,(spec _ hz).mp (ck _ fit hv),(tail_iff hz _ _ _ _).mpr hg⟩

end IU311Internal

#print axioms IU311Internal.projectionTable_open_dense
#print axioms IU311Internal.projectionTest_recovers
#print axioms IU311Internal.density_of_all_projections
