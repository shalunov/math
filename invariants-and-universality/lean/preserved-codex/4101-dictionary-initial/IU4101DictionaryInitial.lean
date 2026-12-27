import IU4101ModelInlet
import IU4101Dictionary

open IU16410 IU823FO IU4101ADRecoding IU4101Dictionary IU4101DenseMixed IU4101Cantor IU4101ProductRows IU4101RawPayload Classical
noncomputable section
namespace IU4101DictionaryInitial
universe u
variable {M K : Model.{u}}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- A membership-initial map with the same natural numbers does not
    require either model to be externally well-founded. -/
structure Inclusion (M K : Model.{u}) where
  i : M.obj → K.obj
  initial : IU4101.Initial i
  omega : i M.omega = K.omega

/-- The exact membership and ω fields of the original pin determine
    the inclusion; no external transitivity or second ontology. -/
def fromOriginal {U V : Type u} [Membership U U] [Membership V V]
    (h : IU4102.ZF U) (H : IU4102.ZF V) {w : U} {w' : V}
    (hw : IU4102.omega w) (hw' : IU4102.omega w') {i : U → V}
    (J : IU4101.Initial i) (same : i w = w') :
    Inclusion (IU4101ModelInlet.ofZF h hw) (IU4101ModelInlet.ofZF H hw') :=
  ⟨i,J,same⟩

namespace Inclusion
variable (J : Inclusion M K)

def number (n : N M) : N K :=
  ⟨J.i n.v,J.omega ▸ (J.initial.mem n.v M.omega).mpr n.ok⟩

theorem number_inj {m n : N M} (e : J.number m = J.number n) : m = n :=
  N.ext (J.initial.one _ _ (congrArg N.v e))

theorem number_surj (n : N K) : ∃ m : N M, J.number m = n := by
  obtain ⟨m,hm,e⟩ := (J.initial.down M.omega n.v).mp (J.omega.symm ▸ n.ok)
  exact ⟨⟨m,hm⟩,N.ext e⟩

theorem zero_obj : J.i M.empty = K.empty := by
  apply K.ext
  intro x
  exact ⟨fun h => by
    obtain ⟨y,hy,_⟩ := (J.initial.down _ _).mp h
    exact (M.empty_spec y hy).elim,fun h => (K.empty_spec x h).elim⟩

theorem number_zero : J.number 0 = 0 := N.ext J.zero_obj

private theorem succ_iff (P : Model.{u}) (a : P.obj) :
    IU4102.succ a (P.succ a) := by
  intro x
  change P.mem x (P.sUnion (P.pair a (P.pair a a))) ↔ P.mem x a ∨ x = a
  simp only [P.union_spec,P.pair_spec]
  constructor
  · rintro ⟨v,r|r,h⟩
    · exact Or.inl (r ▸ h)
    · have e : P.mem x (P.pair a a) := r ▸ h
      exact Or.inr ((P.pair_spec _ _ _).mp e |>.elim id id)
  · rintro (h|rfl)
    · exact ⟨a,.inl rfl,h⟩
    · exact ⟨P.pair x x,.inr rfl,(P.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem number_succ (n : N M) : J.number (S n) = S (J.number n) := by
  apply N.ext
  change J.i (M.succ n.v) = K.succ (J.i n.v)
  have h : IU4102.succ n.v (M.succ n.v) := succ_iff M _
  exact K.ext _ _ fun x => (((J.initial.succAbs _ _).mpr h) x).trans (succ_iff K _ _).symm

theorem number_lt (m n : N M) : J.number m < J.number n ↔ m < n :=
  J.initial.mem m.v n.v

private theorem number_norm (x : M.obj) :
    J.number (asN M x) = asN K (J.i x) := by
  by_cases h : M.mem x M.omega
  · let n : N M := ⟨x,h⟩
    change J.number (asN M n.v) = asN K (J.number n).v
    rw [asN_v,asN_v]
  · have h' : ¬ K.mem (J.i x) K.omega := by
      rw [← J.omega]
      exact fun m => h ((J.initial.mem _ _).mp m)
    have a : asN M x = 0 := by simp [asN,h]
    have b : asN K (J.i x) = 0 := by simp [asN,h']
    rw [a,b,J.number_zero]

theorem object_read (f a : M.obj) : J.i (IU823FO.read M f a) = IU823FO.read K (J.i f) (J.i a) := by
  unfold IU823FO.read
  rcases (pick_iff M.empty (M.atPair f a) _).mp rfl with ⟨h,uniq⟩|⟨h,none⟩
  · symm
    apply pick_spec
    · exact (val_iff _ _ _).mp (J.initial.valUp ((val_iff _ _ _).mpr h))
    · intro b hb
      obtain ⟨d,e,r⟩ := J.initial.value ((val_iff _ _ _).mpr hb)
      exact r.symm.trans (congrArg J.i (uniq d ((val_iff _ _ _).mp e)))
  · rw [h,J.zero_obj]
    apply (pick_iff K.empty (K.atPair (J.i f) (J.i a)) _).mpr
    right
    refine ⟨rfl,?_⟩
    rintro ⟨b,hb,uniq⟩
    obtain ⟨d,e,r⟩ := J.initial.value ((val_iff _ _ _).mpr hb)
    apply none
    refine ⟨d,(val_iff _ _ _).mp e,?_⟩
    intro c hc
    exact J.initial.one _ _ ((uniq _ ((val_iff _ _ _).mp (J.initial.valUp ((val_iff _ _ _).mpr hc)))).trans r.symm)

theorem number_read (f : M.obj) (a : N M) :
    J.number (IU823FO.val M f a) = IU823FO.val K (J.i f) (J.number a) := by
  unfold IU823FO.val
  rw [J.number_norm,J.object_read]
  rfl

/-- Transfer the actual internally coded trace, not external induction
    over potentially nonstandard naturals. -/
theorem iter_abs {s : N M → N M → N M} {t : N K → N K → N K}
    (hs : Step s) (agree : ∀ j v, J.number (s j v) = t (J.number j) (J.number v))
    (b n : N M) : J.number (iter b s n) = iter (J.number b) t (J.number n) := by
  obtain ⟨f,h⟩ := trace_exists b hs n
  have trace : Trace (J.number b) t (J.number n) (J.i f) := by
    constructor
    · rw [← J.number_zero,←J.number_read,h.1]
    · intro j jn
      obtain ⟨k,rfl⟩ := J.number_surj j
      rw [←J.number_succ,←J.number_read,←J.number_read,←agree,h.2 _ ((J.number_lt _ _).mp jn)]
  rw [h.unique,trace.unique,J.number_read]

theorem plus_abs (a b : N M) : J.number (plus a b) = plus (J.number a) (J.number b) :=
  J.iter_abs stS (fun _ v => J.number_succ v) a b

theorem pred_abs (a : N M) : J.number (pred a) = pred (J.number a) := by
  unfold pred
  rw [←J.number_zero]
  exact J.iter_abs (fun h _ => h) (fun _ _ => rfl) _ _

theorem tri_abs (a : N M) : J.number (tri a) = tri (J.number a) := by
  unfold tri
  rw [←J.number_zero]
  exact J.iter_abs stT (fun j v => by rw [J.plus_abs,J.number_succ]) _ _

theorem cp_abs (a b : N M) : J.number (cp a b) = cp (J.number a) (J.number b) := by
  unfold cp
  rw [J.plus_abs,J.tri_abs,J.plus_abs]

theorem lo_abs (a : N M) : J.number (lo a) = lo (J.number a) := by
  have e := congrArg J.number (pair_split a)
  rw [J.cp_abs] at e
  exact (lo_cp _ _).symm.trans (congrArg lo e)

theorem hi_abs (a : N M) : J.number (hi a) = hi (J.number a) := by
  have e := congrArg J.number (pair_split a)
  rw [J.cp_abs] at e
  exact (hi_cp _ _).symm.trans (congrArg hi e)

theorem cut_abs (a b : N M) : J.number (cut a b) = cut (J.number a) (J.number b) :=
  J.iter_abs (fun _ h => h.pred) (fun _ v => J.pred_abs v) _ _

theorem pop_abs (a b : N M) : J.number (pop a b) = pop (J.number a) (J.number b) :=
  J.iter_abs (fun _ h => h.hi) (fun _ v => J.hi_abs v) _ _

theorem look_abs (a b : N M) : J.number (look a b) = look (J.number a) (J.number b) := by
  unfold look
  rw [J.lo_abs,J.pop_abs,J.hi_abs,J.cut_abs,J.pred_abs,J.lo_abs]

theorem bool_abs (a : N M) : J.number (IU823FO.bool a) = IU823FO.bool (J.number a) := by
  have one : J.number 1 = 1 := (J.number_succ 0).trans (congrArg S J.number_zero)
  unfold IU823FO.bool
  by_cases h : a = 0
  · subst a
    simp only [J.number_zero,ite_true]
  · have q : J.number a ≠ 0 := fun e => h (J.number_inj (e.trans J.number_zero.symm))
    rw [ite_eq_right h,ite_eq_right q,one]

theorem tab_abs {f : Fn M} {g : Fn K} (hf : Inside f)
    (eq : ∀ i, J.number (f i) = g (J.number i)) (a : N M) :
    J.number (tab a f) = tab (J.number a) g := by
  unfold tab stack
  rw [J.cp_abs,←J.number_zero]
  have step : Step (fun i w => cp (f i) w) := fun d e => ((FnV.fixed hf).call d).cp e
  exact congrArg (cp (J.number a))
    (J.iter_abs step (fun j v => by rw [J.cp_abs,eq]) 0 a)

theorem canonical_abs (a : N M) : Canonical (J.number a) ↔ Canonical a := by
  have h : Inside (fun i => IU823FO.bool (look a i)) :=
    graph_exists (((Num.const a).look (Num.norm (V.root M))).bool)
  unfold Canonical normalize
  have e := J.tab_abs (g:=fun i => IU823FO.bool (look (J.number a) i)) h
    (fun j => by rw [J.bool_abs,J.look_abs]) (lo a)
  rw [J.lo_abs] at e
  rw [←e]
  exact ⟨J.number_inj,congrArg J.number⟩

theorem level_abs (n a : N M) : Level (J.number n) (J.number a) ↔ Level n a := by
  unfold Level
  rw [J.canonical_abs,←J.lo_abs]
  exact and_congr Iff.rfl ⟨J.number_inj,congrArg J.number⟩

theorem clash_abs (a b : N M) : Clash (J.number a) (J.number b) ↔ Clash a b := by
  unfold Clash
  rw [J.canonical_abs,J.canonical_abs,←J.lo_abs,←J.lo_abs]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_,?_⟩)
  · rintro ⟨k,ka,kb,ne⟩
    obtain ⟨i,rfl⟩ := J.number_surj k
    rw [←J.look_abs,←J.look_abs,←J.bool_abs,←J.bool_abs] at ne
    exact ⟨i,(J.number_lt _ _).mp ka,(J.number_lt _ _).mp kb,fun e => ne (congrArg J.number e)⟩
  · rintro ⟨i,ia,ib,n⟩
    refine ⟨J.number i,(J.number_lt _ _).mpr ia,(J.number_lt _ _).mpr ib,?_⟩
    rw [←J.look_abs,←J.look_abs,←J.bool_abs,←J.bool_abs]
    exact fun e => n (J.number_inj e)

/-- Same literal numerical dictionary matrices in the outer model;
    Row towers and chart maps may have additional outer-model points. -/
theorem dictionary_matrices_abs {D F : M.obj}
    (d : ∀ n w : N M, IU4102.val D n.v w.v ↔ Level n w)
    (f : ∀ n w : N M, IU4102.val F n.v w.v ↔ Clash n w) :
    (∀ n w : N K, IU4102.val (J.i D) n.v w.v ↔ Level n w) ∧
    ∀ n w : N K, IU4102.val (J.i F) n.v w.v ↔ Clash n w := by
  constructor
  · intro n w
    obtain ⟨a,rfl⟩ := J.number_surj n
    obtain ⟨b,rfl⟩ := J.number_surj w
    exact (J.initial.valAbs D a.v b.v).trans ((d a b).trans (J.level_abs a b).symm)
  · intro n w
    obtain ⟨a,rfl⟩ := J.number_surj n
    obtain ⟨b,rfl⟩ := J.number_surj w
    exact (J.initial.valAbs F a.v b.v).trans ((f a b).trans (J.clash_abs a b).symm)

def real (x : Real M) : Real K :=
  ⟨J.i x.v,fun y hy => by
    obtain ⟨z,hz,e⟩ := (J.initial.down x.v y).mp hy
    exact e ▸ J.omega ▸ (J.initial.mem _ _).mpr (x.sub _ hz)⟩

theorem bit_abs (x : Real M) (n : N M) :
    J.number (bit x n) = bit (J.real x) (J.number n) := by
  have one : J.number 1 = 1 := (J.number_succ 0).trans (congrArg S J.number_zero)
  unfold bit
  change J.number (if M.mem n.v x.v then 1 else 0) = if K.mem (J.i n.v) (J.i x.v) then 1 else 0
  have tr : K.mem (J.i n.v) (J.i x.v) ↔ M.mem n.v x.v := J.initial.mem _ _
  by_cases h : M.mem n.v x.v
  · simp only [h,tr.mpr h,ite_true,one]
  · have h' := fun q => h (tr.mp q)
    rw [ite_eq_right h,ite_eq_right (show ¬K.mem (J.i n.v) (J.i x.v) from h'),J.number_zero]

theorem fits_abs (x : Real M) (n : N M) : Fits (J.real x) (J.number n) ↔ Fits x n := by
  unfold Fits
  rw [←J.lo_abs]
  constructor
  · intro a k kn
    have e := a (J.number k) ((J.number_lt _ _).mpr kn)
    rw [←J.bit_abs,←J.look_abs,←J.bool_abs] at e
    exact J.number_inj e
  · intro a k kn
    obtain ⟨i,rfl⟩ := J.number_surj k
    rw [←J.bit_abs,←J.look_abs,←J.bool_abs]
    exact congrArg J.number (a i ((J.number_lt _ _).mp kn))

theorem view_abs (a : M.obj) : J.real (view M a) = view K (J.i a) := by
  apply Real.by_bit
  intro y
  obtain ⟨x,rfl⟩ := J.number_surj y
  have bv (P : Model.{u}) (z : P.obj) (k : N P) :
      bit (view P z) k = if P.mem k.v z then 1 else 0 := by
    have inside : Inside (fun (n : N P) => if P.mem n.v z then 1 else 0) :=
      graph_exists (Num.cond ((Num.norm (V.root P)).v.mem (V.const z)) (Num.const _) (Num.const _))
    have t := inside.bit_tape k
    unfold view
    rw [t]
    by_cases h : P.mem k.v z
    · simp [h,IU823FO.bool,nz]
    · simp [h,IU823FO.bool]
  rw [←J.bit_abs,bv,bv]
  have h := J.initial.mem x.v a
  change K.mem (J.i x.v) (J.i a) ↔ M.mem x.v a at h
  change _ = if K.mem (J.i x.v) (J.i a) then 1 else 0
  have one : J.number 1 = 1 := (J.number_succ 0).trans (congrArg S J.number_zero)
  by_cases test : M.mem x.v a
  · rw [ite_eq_left test,ite_eq_left (h.mpr test),one]
  · have no : ¬ K.mem (J.i x.v) (J.i a) := fun e => test (h.mp e)
    rw [ite_eq_right test,ite_eq_right no,J.number_zero]

theorem real_inj {x y : Real M} (e : J.real x = J.real y) : x = y :=
  Real.ext (J.initial.one _ _ (congrArg Real.v e))

theorem zero_encode_abs (x : M.obj) :
    J.real (zeroEncode x) = zeroEncode (J.i x) := by
  apply Real.by_bit
  intro i
  obtain ⟨k,rfl⟩ := J.number_surj i
  have b (P : Model.{u}) (y : P.obj) (i : N P) :
      bit (zeroEncode y) i = IU823FO.bool (IU823FO.val P y i) := by
    unfold zeroEncode
    exact (graph_exists ((FnV.rd (V.const y)).call (Num.norm (V.root P)))).bit_tape i
  rw [←J.bit_abs,b,b,J.bool_abs,J.number_read]

theorem encoded_product_abs {A y : M.obj} {B : K.obj}
    (agree : ∀ i : N M,
      IU823FO.read K (IU823FO.read K B (J.number i).v) (J.i (IU823FO.read M y i.v)) =
        J.i (IU823FO.read M (IU823FO.read M A i.v) (IU823FO.read M y i.v))) :
    J.real (encodedProduct A y) = encodedProduct B (J.i y) := by
  apply Real.by_bit
  intro n
  obtain ⟨i,j,rfl⟩ := pairing_onto n
  obtain ⟨k,rfl⟩ := J.number_surj i
  obtain ⟨l,rfl⟩ := J.number_surj j
  rw [←J.cp_abs,←J.bit_abs,encoded_product_bit,J.cp_abs,encoded_product_bit]
  rw [J.bit_abs]
  congr 1
  unfold encodedSlot
  have h : IU823FO.read K (J.i y) (J.number k).v = J.i (IU823FO.read M y k.v) :=
    (J.object_read y k.v).symm
  rw [h,agree,J.view_abs]

/-- An actual compatible target readout yields precisely the same
    cylinder test on each point in the smaller model. -/
theorem target_rows_abs {C c T Y f : M.obj} {C' T' Y' g : K.obj}
    (yr : ∀ x, M.mem x Y ↔ IU4102.row C c x)
    (yr' : ∀ x, K.mem x Y' ↔ IU4102.row C' (J.i c) x)
    (basis : ∀ w : N M, ∀ x, IU4102.row T w.v x ↔
      M.mem x Y ∧ Canonical w ∧ IU4101Cantor.Fits (view M (IU823FO.read M f x)) w)
    (basis' : ∀ w : N K, ∀ x, IU4102.row T' w.v x ↔
      K.mem x Y' ∧ Canonical w ∧ IU4101Cantor.Fits (view K (IU823FO.read K g x)) w)
    (fit : ∀ y, IU4102.row C c y →
      IU4102.row C' (J.i c) (J.i y) ∧
      IU823FO.read K g (J.i y) = J.i (IU823FO.read M f y))
    {x : M.obj} (hx : IU4102.row C c x) (w : N M) :
    IU4102.row T' (J.number w).v (J.i x) ↔ IU4102.row T w.v x := by
  obtain ⟨h,hr⟩ := fit x hx
  rw [basis',basis,hr,←J.view_abs,J.canonical_abs,J.fits_abs,
    and_iff_right ((yr' _).mpr h),and_iff_right ((yr _).mpr hx)]

end Inclusion

open IU4101ChartLift in
/-- A single genuine internal chart recursion plus its literal stage
    equation, which the earlier chart-existence endpoint did not expose. -/
structure RowRecursion (a L C F : M.obj) : Prop where
  fam : IU4102.fam F (IU4102.el a)
  step : ∀ i, M.mem i a → ∃ r, IU4103.past F i r ∧
    IU823FO.read M F i = stage L C i r
  chart : ∀ i, M.mem i a → CantorMap (IU4102.row C i) (IU823FO.read M F i)

open IU4101ChartLift InvariantsUniversality.Chapter6.InternalJ in
theorem row_recursion (HZ : IU4102.ZF M.obj) {a L C E Q : M.obj}
    (oa : IU4102.ord a) (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (slot : ∀ i, M.mem i a → IU4102.lim i → ∀ k, IU4102.Native.LadderDomain L i k ↔ M.mem k M.omega) :
    ∃ F, RowRecursion a L C F := by
  let A := (base M).up.up
  let i := (V.root M).up.up
  let R := (V.last (base M)).up
  let y := V.last (base M).up
  obtain ⟨p,s,e⟩ := compile_stage (y.eq (stage_code (V.const L) (V.const C) i R))
  have tot : IU4102.Native.RecTotal p s a := fun i R _ _ => ⟨stage L C i R,e i R⟩
  obtain ⟨F,rf⟩ := IU4102.Native.internalFunctionalRecursion HZ oa tot a (.inr rfl)
  have step (i : M.obj) (ia : M.mem i a) :
      ∃ r, IU4103.past F i r ∧ IU823FO.read M F i = stage L C i r := by
    obtain ⟨r,pr,er⟩ := rf.2 i (IU823FO.read M F i) ia (legal_read_old rf.1 ia)
    exact ⟨r,pr,(e i r _).mp er⟩
  have asRead (i : M.obj) (ia : M.mem i a) :
      IU4102.el (IU823FO.read M C i) = IU4102.row C i :=
    funext fun x => propext (row_read tw (.inl ia) x)
  refine ⟨F,rf.1,step,?_⟩
  have zero : D (base M) (fun i => ¬ CantorMap (IU4102.el (IU823FO.read M C i)) (IU823FO.read M F i)) :=
    (cantorMap_code ((V.const C).rd (V.root M)) ((V.const F).rd (V.root M))).neg
  obtain ⟨B,bad⟩ := sep a zero
  intro i ia
  rw [←asRead i ia]
  apply Classical.byContradiction
  intro error
  have eB := (bad i).mpr ⟨ia,error⟩
  obtain ⟨j,jB,min⟩ := M.foundation B (fun eq => M.empty_spec i (eq ▸ eB))
  obtain ⟨ja,jbad⟩ := (bad j).mp jB
  obtain ⟨r,pr,es⟩ := step j ja
  apply jbad
  rw [asRead j ja,es]
  apply stage_good HZ tw lad (.inl ja) (slot j ja)
  intro k kj
  have ka : M.mem k a := oa.1 j ja k kj
  have good : CantorMap (IU4102.el (IU823FO.read M C k)) (IU823FO.read M F k) :=
    Classical.byContradiction fun e => min k kj ((bad k).mpr ⟨ka,e⟩)
  rw [past_read rf.1 pr kj ka,←asRead k ka]
  exact good

open IU4101ChartLift in
private theorem stage_eval {L C j r x : M.obj} (hx : M.mem x (IU823FO.read M C j)) :
    IU823FO.read M (stage L C j r) x =
      if IU4102.void j then (zeroEncode x).v else (encodedProduct (childMaps L j r) x).v := by
  unfold stage
  by_cases h : IU4102.void j
  · simp only [h,ite_true]
    obtain ⟨g,e⟩ := built_graph (IU823FO.read M C j) (P:=fun _ => True)
      ((FnV.rd (V.root M)).tape.v) (fun _ _ => trivial)
    exact read_old g ((e _ _).mpr ⟨hx,rfl⟩)
  · simp only [h,ite_false]
    obtain ⟨g,e⟩ := built_graph (IU823FO.read M C j) (P:=fun _ => True)
      (encoded_product_code (V.const (childMaps L j r)) (V.root M)).v (fun _ _ => trivial)
    exact read_old g ((e _ _).mpr ⟨hx,rfl⟩)


namespace Inclusion

open IU4101ChartLift in
private theorem child_abs (J : Inclusion M K)
    (HM : IU4102.ZF M.obj) (HK : IU4102.ZF K.obj) {L i : M.obj} (nz : ¬ IU4102.void i)
    (k : N M) :
    childRank (J.i L) (J.i i) (J.number k) = J.i (childRank L i k) := by
  by_cases h : IU4102.lim i
  · have h' := (J.initial.limAbs _).mpr h
    unfold childRank
    rw [ite_eq_left h,ite_eq_left h',←J.object_read]
    exact (J.object_read (IU823FO.read M L i) k.v).symm
  · obtain ⟨b,s⟩ : ∃ b, IU4102.succ b i :=
      Classical.byContradiction (fun e => h ⟨nz,e⟩)
    rw [childRank_succ HM s k,childRank_succ HK ((J.initial.succAbs _ _).mpr s)]

open IU4101ChartLift InvariantsUniversality.Chapter6.InternalJ in
/-- The two independently built internal transfinite chart maps agree
    on every genuine smaller-model point. The larger row need not
    equal the image of the smaller row; it can have additional points. -/
theorem row_recursion_read_abs (J : Inclusion M K)
    (HM : IU4102.ZF M.obj) (HK : IU4102.ZF K.obj)
    {a L C E Q F : M.obj} {C' E' Q' F' : K.obj}
    (tw' : IU4102.tower K.omega (J.i a) (J.i L) C' E' Q')
    (oa : IU4102.ord a) (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (slot : ∀ i, M.mem i a → IU4102.lim i → ∀ k, IU4102.Native.LadderDomain L i k ↔ M.mem k M.omega)
    (inner : RowRecursion a L C F) (outer : RowRecursion (J.i a) (J.i L) C' F')
    (rowUp : ∀ i, M.mem i a → ∀ x, IU4102.row C i x → IU4102.row C' (J.i i) (J.i x)) :
    ∀ i, M.mem i a → ∀ x, IU4102.row C i x →
      IU823FO.read K (IU823FO.read K F' (J.i i)) (J.i x) =
        J.i (IU823FO.read M (IU823FO.read M F i) x) := by
  let ok := fun j : K.obj => ∀ x,
    K.mem x (IU823FO.read K (J.i C) j) →
      IU823FO.read K (IU823FO.read K F' j) x =
        IU823FO.read K (IU823FO.read K (J.i F) j) x
  have code : D (base K) (fun j => ¬ ok j) := by
    apply D.neg
    apply D.all
    let j := (V.root K).up
    let x := V.last (base K)
    exact (x.mem ((V.const (J.i C)).rd j)).imp
      ((((V.const F').rd j).rd x).eq (((V.const (J.i F)).rd j).rd x))
  obtain ⟨Bad,bad⟩ := sep (J.i a) code
  have readC (i : M.obj) : IU823FO.read K (J.i C) (J.i i) = J.i (IU823FO.read M C i) :=
    (J.object_read C i).symm
  have readF (i x : M.obj) : IU823FO.read K (IU823FO.read K (J.i F) (J.i i)) (J.i x) =
      J.i (IU823FO.read M (IU823FO.read M F i) x) := by
    rw [←J.object_read,←J.object_read]
  have all : ∀ j, K.mem j (J.i a) → ok j := by
    intro j ja
    apply Classical.byContradiction
    intro nj
    have jBad := (bad j).mpr ⟨ja,nj⟩
    obtain ⟨s,sBad,min⟩ := K.foundation Bad (fun e => K.empty_spec j (e ▸ jBad))
    obtain ⟨sa,nok⟩ := (bad s).mp sBad
    obtain ⟨i,ia,e⟩ := (J.initial.down a s).mp sa
    subst s
    apply nok
    intro x xC
    rw [readC] at xC
    obtain ⟨y,yC,rfl⟩ := (J.initial.down (IU823FO.read M C i) x).mp xC
    have yr := (row_read tw (.inl ia) y).mp yC
    have yC' : K.mem (J.i y) (IU823FO.read K C' (J.i i)) :=
      (row_read tw' (.inl sa) _).mpr (rowUp i ia y yr)
    obtain ⟨r,pr,st⟩ := inner.step i ia
    obtain ⟨r',pr',st'⟩ := outer.step (J.i i) sa
    change IU823FO.read K (IU823FO.read K F' (J.i i)) (J.i y) = _
    rw [readF,st,st',stage_eval yC,stage_eval yC']
    by_cases z : IU4102.void i
    · rw [ite_eq_left z,ite_eq_left ((J.initial.voidAbs i).mpr z)]
      exact (congrArg Real.v (J.zero_encode_abs y)).symm
    · rw [ite_eq_right z,ite_eq_right (fun h => z ((J.initial.voidAbs i).mp h))]
      apply Eq.symm
      change (J.real (encodedProduct (childMaps L i r) y)).v =
        (encodedProduct (childMaps (J.i L) (J.i i) r') (J.i y)).v
      apply congrArg Real.v
      apply J.encoded_product_abs
      intro k
      let l := childRank L i k
      have li : M.mem l i := by
        by_cases u : IU4102.lim i
        · exact (childRank_limit lad u (slot i ia u) k).2
        · obtain ⟨b,t⟩ : ∃ b, IU4102.succ b i := Classical.byContradiction (fun e => u ⟨z,e⟩)
          change M.mem (childRank L i k) i
          rw [childRank_succ HM t k]
          exact (t b).mpr (.inr rfl)
      have la : M.mem l a := oa.1 i ia l li
      have impl : ok (J.i l) := Classical.byContradiction fun n =>
        min (J.i l) ((J.initial.mem _ _).mpr li) ((bad _).mpr ⟨(J.initial.mem _ _).mpr la,n⟩)
      have iy : IU4102.row C l (IU823FO.read M y k.v) := by
        have t := (nonzero_row HM tw lad (.inl ia) z (slot i ia) y).mp yr
        exact t.2 k _ (legal_read_old t.1 k.ok)
      have iC : K.mem (J.i (IU823FO.read M y k.v)) (IU823FO.read K (J.i C) (J.i l)) := by
        rw [readC]
        exact (J.initial.mem _ _).mpr ((row_read tw (.inl la) _).mpr iy)
      have read := impl _ iC
      have lk := J.child_abs HM HK (L:=L) z k
      rw [childMaps_read,childMaps_read,lk,
        past_read inner.fam pr li la,
        past_read outer.fam pr' ((J.initial.mem _ _).mpr li) ((J.initial.mem _ _).mpr la)]
      exact read.trans (readF l (IU823FO.read M y k.v))
  intro i ia x hx
  have xm : K.mem (J.i x) (IU823FO.read K (J.i C) (J.i i)) := by
    rw [readC]
    exact (J.initial.mem _ _).mpr ((row_read tw (.inl ia) x).mpr hx)
  exact (all _ ((J.initial.mem _ _).mpr ia) _ xm).trans (readF _ _)


theorem ladder_domain_abs (J : Inclusion M K) (L i : M.obj) {k : K.obj} :
    IU4102.Native.LadderDomain (J.i L) (J.i i) k ↔
      ∃ t, IU4102.Native.LadderDomain L i t ∧ J.i t = k := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨t,s,p,e,_⟩ := J.initial.relBack h
    exact ⟨t,⟨s,p⟩,e⟩
  · rintro ⟨t,⟨s,h⟩,rfl⟩
    exact ⟨J.i s,(J.initial.relAbs _ _ _ _).mpr h⟩

open IU4101ChartLift InvariantsUniversality.Chapter6.InternalJ in
/-- Actual paired canonical chart dictionaries on the two rank towers.
    The same internal matrices are shared via the membership-initial
    inclusion, and precisely the old target row tests are absolute
    along that inclusion. -/
theorem paired_target_dictionaries (J : Inclusion M K)
    (HM : IU4102.ZF M.obj) (HK : IU4102.ZF K.obj)
    {a L C E Q : M.obj} {C' E' Q' : K.obj}
    (oa : IU4102.ord a) (oa' : IU4102.ord (J.i a))
    (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (tw' : IU4102.tower K.omega (J.i a) (J.i L) C' E' Q')
    (lad' : IU4102.ladder K.omega (J.i a) (J.i L))
    (slot : ∀ i, M.mem i a → IU4102.lim i → ∀ k, IU4102.Native.LadderDomain L i k ↔ M.mem k M.omega) :
    ∃ D F, IU4101.Matrix M.omega D ∧ IU4101.Matrix M.omega F ∧
      ∀ c, M.mem c a → ∃ Y T Y' T',
        (∀ x, M.mem x Y ↔ IU4102.row C c x) ∧
        (∀ x, K.mem x Y' ↔ IU4102.row C' (J.i c) x) ∧
        IU4101.Basic M.omega Y T ∧ IU4101.Basic K.omega Y' T' ∧
        IU4101.Dictionary M.omega D F C c T ∧
        IU4101.Dictionary K.omega (J.i D) (J.i F) C' (J.i c) T' ∧
        ∀ x, IU4102.row C c x → ∀ j : N M,
          IU4102.row T' (J.number j).v (J.i x) ↔ IU4102.row T j.v x := by
  have slot' (j : K.obj) (ja : K.mem j (J.i a)) (lim : IU4102.lim j) (k : K.obj) :
      IU4102.Native.LadderDomain (J.i L) j k ↔ K.mem k K.omega := by
    obtain ⟨i,ia,rfl⟩ := (J.initial.down a j).mp ja
    rw [J.ladder_domain_abs,←J.omega]
    change _ ↔ k ∈ J.i M.omega
    rw [J.initial.down]
    exact exists_congr fun t => and_congr_left' (slot i ia ((J.initial.limAbs i).mp lim) t)
  have rows (i : M.obj) (ia : M.mem i a) (x : M.obj) (hx : IU4102.row C i x) :
      IU4102.row C' (J.i i) (J.i x) := by
    have twK : IU4102.tower (J.i M.omega) (J.i a) (J.i L) C' E' Q' := J.omega.symm ▸ tw'
    have ladK : IU4102.ladder (J.i M.omega) (J.i a) (J.i L) := J.omega.symm ▸ lad'
    exact (IU4101.towerAbsolute HK HM J.initial tw twK ladK oa' (.inl ia)).1 x hx
  obtain ⟨FM,rm⟩ := row_recursion HM oa tw lad slot
  obtain ⟨FK,rk⟩ := row_recursion HK oa' tw' lad' slot'
  have agree := J.row_recursion_read_abs HM HK tw' oa tw lad slot rm rk rows
  obtain ⟨D,F,md,mf,ld,cf⟩ := actual_dictionary_matrices M
  obtain ⟨ld',cf'⟩ := J.dictionary_matrices_abs ld cf
  refine ⟨D,F,md,mf,fun c ca => ?_⟩
  let Y := IU823FO.read M C c
  let Y' := IU823FO.read K C' (J.i c)
  let fm := IU823FO.read M FM c
  let fk := IU823FO.read K FK (J.i c)
  have ca' : K.mem (J.i c) (J.i a) := (J.initial.mem _ _).mpr ca
  have yr (x : M.obj) : M.mem x Y ↔ IU4102.row C c x := row_read tw (.inl ca) x
  have yr' (x : K.obj) : K.mem x Y' ↔ IU4102.row C' (J.i c) x := row_read tw' (.inl ca') x
  have em : IU4102.row C c = IU4102.el Y := funext fun x => propext (yr x).symm
  have ek : IU4102.row C' (J.i c) = IU4102.el Y' := funext fun x => propext (yr' x).symm
  have am := rm.chart c ca
  have ak := rk.chart (J.i c) ca'
  have gm : IU4102.graph fm (IU4102.el Y) (IU4102.el (cantor M)) := em ▸ am.graph
  have gk : IU4102.graph fk (IU4102.el Y') (IU4102.el (cantor K)) := ek ▸ ak.graph
  obtain ⟨T,bm,_,tm⟩ := canonical_target_basis gm am.onto am.inj
  obtain ⟨T',bk,_,tk⟩ := canonical_target_basis gk ak.onto ak.inj
  refine ⟨Y,T,Y',T',yr,yr',bm,bk,target_dictionary gm am.onto yr tm ld cf,
    target_dictionary gk ak.onto yr' tk ld' cf',?_⟩
  intro x hx j
  exact J.target_rows_abs yr yr' tm tk (fun y hy => ⟨rows c ca y hy,agree c ca y hy⟩) hx j


open IU4101ChartLift InvariantsUniversality.Chapter6.InternalJ in
/-- Fix the outer selected chart before passing to a smaller universe.
    Its exact basis need not be rebuilt or replaced to reflect the
    dictionary and output comparisons. -/
theorem fixed_outer_chart_dictionary (J : Inclusion M K)
    (HM : IU4102.ZF M.obj) (HK : IU4102.ZF K.obj)
    {a L C E Q D F : M.obj} {C' E' Q' FK Y' T' : K.obj}
    (oa : IU4102.ord a) (oa' : IU4102.ord (J.i a))
    (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (tw' : IU4102.tower K.omega (J.i a) (J.i L) C' E' Q')
    (lad' : IU4102.ladder K.omega (J.i a) (J.i L))
    (slot : ∀ i, M.mem i a → IU4102.lim i → ∀ k, IU4102.Native.LadderDomain L i k ↔ M.mem k M.omega)
    (ld : ∀ n w : N M, IU4102.val D n.v w.v ↔ Level n w)
    (cf : ∀ n w : N M, IU4102.val F n.v w.v ↔ Clash n w)
    {c : M.obj} (ca : M.mem c a)
    (rk : RowRecursion (J.i a) (J.i L) C' FK)
    (yr' : ∀ x, K.mem x Y' ↔ IU4102.row C' (J.i c) x)
    (tests : ∀ w : N K, ∀ x, IU4102.row T' w.v x ↔
      K.mem x Y' ∧ Canonical w ∧ IU4101Cantor.Fits (view K (IU823FO.read K (IU823FO.read K FK (J.i c)) x)) w) :
    ∃ Y T, (∀ x, M.mem x Y ↔ IU4102.row C c x) ∧
      IU4101.Basic M.omega Y T ∧ IU4101.Dictionary M.omega D F C c T ∧
      IU4101.Dictionary K.omega (J.i D) (J.i F) C' (J.i c) T' ∧
      ∀ x, IU4102.row C c x → ∀ j : N M,
        IU4102.row T' (J.number j).v (J.i x) ↔ IU4102.row T j.v x := by
  have rows (i : M.obj) (ia : M.mem i a) (x : M.obj) (hx : IU4102.row C i x) :
      IU4102.row C' (J.i i) (J.i x) := by
    have twK : IU4102.tower (J.i M.omega) (J.i a) (J.i L) C' E' Q' := J.omega.symm ▸ tw'
    have ladK : IU4102.ladder (J.i M.omega) (J.i a) (J.i L) := J.omega.symm ▸ lad'
    exact (IU4101.towerAbsolute HK HM J.initial tw twK ladK oa' (.inl ia)).1 x hx
  obtain ⟨FM,rm⟩ := row_recursion HM oa tw lad slot
  have agree := J.row_recursion_read_abs HM HK tw' oa tw lad slot rm rk rows
  obtain ⟨ld',cf'⟩ := J.dictionary_matrices_abs ld cf
  let Y := IU823FO.read M C c
  let fm := IU823FO.read M FM c
  let fk := IU823FO.read K FK (J.i c)
  have yr (x : M.obj) : M.mem x Y ↔ IU4102.row C c x := row_read tw (.inl ca) x
  have ca' : K.mem (J.i c) (J.i a) := (J.initial.mem _ _).mpr ca
  have em : IU4102.row C c = IU4102.el Y := funext fun x => propext (yr x).symm
  have ek : IU4102.row C' (J.i c) = IU4102.el Y' := funext fun x => propext (yr' x).symm
  have am := rm.chart c ca
  have ak := rk.chart (J.i c) ca'
  have gm : IU4102.graph fm (IU4102.el Y) (IU4102.el (cantor M)) := em ▸ am.graph
  have gk : IU4102.graph fk (IU4102.el Y') (IU4102.el (cantor K)) := ek ▸ ak.graph
  obtain ⟨T,bm,_,tm⟩ := canonical_target_basis gm am.onto am.inj
  refine ⟨Y,T,yr,bm,target_dictionary gm am.onto yr tm ld cf,
    target_dictionary gk ak.onto yr' tests ld' cf',?_⟩
  intro x hx j
  exact J.target_rows_abs yr yr' tm tests (fun y hy => ⟨rows c ca y hy,agree c ca y hy⟩) hx j

end Inclusion
end IU4101DictionaryInitial
