import IU4101RawCoordinates
import IU4101InternalEnumeration
import IU4101SignedBasis
import IU4101DenseMixed

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift Classical
open IU4101RawCoordinates IU4101InternalEnumeration
noncomputable section
namespace IU4101RawPayload
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 5500000
set_option maxRecDepth 7300

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def rank (I : M.obj) (j : N M) :=
  pick M.empty (fun i => M.atPair I i j.v)

theorem rank_code {I : Γ → M.obj} (dI : V A I) {j : Γ → N M} (dj : Num A j) :
    V A (fun t => rank (I t) (j t)) :=
  V.pick (r:=fun t i => M.atPair (I t) i (j t).v) (V.const M.empty)
    (((V.last A).ord dj.up.v).mem dI.up)

theorem rank_spec {I i : M.obj} {j : N M}
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y)
    (v : IU4102.val I i j.v) : rank I j = i :=
  pick_spec ((val_iff _ _ _).mp v) (fun _ h => inj _ _ _ ((val_iff _ _ _).mpr h) v)

def datum (D I : M.obj) (c : N M) :=
  read M (read M D (rank I (lo c))) (lo (hi c)).v

def digit (D I : M.obj) (c : N M) :=
  val M (datum D I c) (hi (hi c))

def mask (D I : M.obj) (c : N M) :=
  if M.mem (hi (hi c)).v (datum D I c) then (1 : N M) else 0

def binaryDigit (D I : M.obj) (c : N M) :=
  if IU4102.void (rank I (lo c)) then IU823FO.bool (digit D I c) else mask D I c

theorem datum_code {D I : Γ → M.obj} (dD : V A D) (dI : V A I) {c : Γ → N M} (dc : Num A c) :
    V A (fun t => datum (D t) (I t) (c t)) :=
  (dD.rd (rank_code dI dc.lo)).rd dc.hi.lo.v

theorem digit_code {D I : Γ → M.obj} (dD : V A D) (dI : V A I) {c : Γ → N M} (dc : Num A c) :
    Num A (fun t => digit (D t) (I t) (c t)) :=
  (FnV.rd (datum_code dD dI dc)).call dc.hi.hi

theorem binary_code {D I : Γ → M.obj} (dD : V A D) (dI : V A I) {c : Γ → N M} (dc : Num A c) :
    Num A (fun t => binaryDigit (D t) (I t) (c t)) := by
  unfold binaryDigit mask
  exact Num.cond (zero_code (rank_code dI dc.lo)) (digit_code dD dI dc).bool
    (Num.cond (dc.hi.hi.v.mem (datum_code dD dI dc)) (Num.const 1) (Num.const 0))

def naturalPayload (D I L : M.obj) : Fn M := fun n => digit D I (enum L n)
def binaryPayload (D I B : M.obj) : Real M := tape (fun n => binaryDigit D I (enum B n))

theorem natural_payload_code {D I L : Γ → M.obj} (dD : V A D) (dI : V A I) (dL : V A L) :
    FnV A (fun t => naturalPayload (D t) (I t) (L t)) :=
  digit_code dD.up dI.up (enum_code dL.up (Num.norm (V.last A)))

theorem binary_payload_code {D I B : Γ → M.obj} (dD : V A D) (dI : V A I) (dB : V A B) :
    RV A (fun t => binaryPayload (D t) (I t) (B t)) :=
  (show FnV A (fun t i => binaryDigit (D t) (I t) (enum (B t) i)) from
    binary_code dD.up dI.up (enum_code dB.up (Num.norm (V.last A)))).tape

theorem natural_payload_inside (D I L : M.obj) : Inside (naturalPayload D I L) :=
  graph_exists (digit_code (V.const D) (V.const I) (enum_code (V.const L) (Num.norm (V.root M))))

theorem binary_payload_bit (D I B : M.obj) (n : N M) :
    bit (binaryPayload D I B) n = binaryDigit D I (enum B n) := by
  have d : Inside (fun j => binaryDigit D I (enum B j)) := graph_exists
    (binary_code (V.const D) (V.const I) (enum_code (V.const B) (Num.norm (V.root M))))
  unfold binaryPayload
  rw [d.bit_tape]
  unfold binaryDigit mask
  split
  · unfold IU823FO.bool
    split <;> simp [nz]
  · split <;> simp [IU823FO.bool,nz]

private theorem exactDatum {D I a i f v : M.obj} {r k n : N M}
    (raw : IU4102.Native.RawAddressData M.omega a D)
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y)
    (ir : IU4102.val I i r.v) (di : IU4102.val D i f)
    {P : M.obj → Prop} (gf : IU4102.graph f (IU4102.el M.omega) P)
    (kv : IU4102.val f k.v v) : datum D I (coord r k n) = v := by
  unfold datum coord
  rw [lo_cp,hi_cp,lo_cp,rank_spec inj ir,read_old raw.family di,read_old gf kv]

private theorem readDigit {d m : M.obj} {n : N M} {Q : M.obj → Prop}
    (g : IU4102.graph d (IU4102.el M.omega) Q)
    (h : IU4102.val d n.v m) (hm : M.mem m M.omega) :
    (val M d n).v = m := by
  unfold val
  rw [read_old g h]
  exact congrArg N.v (asN_v (⟨m,hm⟩ : N M))

private theorem zeroOrOne (H : IU4102.ZF M.obj) {m : M.obj} (h : IU4102.Native.Bits m) :
    m = M.empty ∨ m = (1 : N M).v := by
  rcases h with z|⟨x,hx,h⟩
  · exact .inl (IU4103.emptyEq H z M.empty_spec)
  · have ex := IU4103.emptyEq H hx M.empty_spec
    subst x
    exact .inr (M.ext _ _ fun z => (h z).trans
      (IU633FO.succMem (M:=M) (i:=(0 : N M)) (x:=z)).symm)

/-- Exact arithmetic reads of all three physical telemetry laws; the
    binary case includes both on and off masks. -/
theorem raw_readback (H : IU4102.ZF M.obj) (hw : IU4102.omega M.omega)
    {D I a i : M.obj} {r k n m : N M}
    (raw : IU4102.Native.RawAddressData M.omega a D)
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y)
    (ia : M.mem i a) (ir : IU4102.val I i r.v) :
    (IU4102.void i → (IU4102.Native.RawTest D i k.v n.v m.v ↔
      (binaryDigit D I (coord r k n)).v = m.v)) ∧
    ((∃ j, IU4102.succ j i) → (IU4102.Native.RawTest D i k.v n.v m.v ↔
      binaryDigit D I (coord r k n) = 1)) ∧
    (IU4102.lim i → (IU4102.Native.RawTest D i k.v n.v m.v ↔
      (digit D I (coord r k n)).v = m.v)) := by
  obtain ⟨f,df⟩ := IU4103.total raw.family ia
  refine ⟨?_,?_,?_⟩
  · intro z
    have g := raw.base i f df z
    obtain ⟨d,kd⟩ := IU4103.total g k.ok
    have hd := (IU4103.typed g kd).2
    obtain ⟨w,nw⟩ := IU4103.total hd n.ok
    have b := (IU4103.typed hd nw).2
    have bo := IU4102.Native.bitsInsideOmega H hw b
    have vd := readDigit hd nw bo
    have br : binaryDigit D I (coord r k n) = val M d n := by
      unfold binaryDigit
      have rankEq : rank I (lo (coord r k n)) = i := by rw [coord,lo_cp,rank_spec inj ir]
      rw [rankEq,ite_eq_left z]
      have dig : digit D I (coord r k n) = val M d n := by
        unfold digit
        rw [exactDatum raw inj ir df g kd,coord,hi_cp,hi_cp]
      rw [dig]
      rcases zeroOrOne H b with q|q
      · have e : val M d n = 0 := N.ext (vd.trans q)
        simp [e,IU823FO.bool]
      · have e : val M d n = 1 := N.ext (vd.trans q)
        simp [e,IU823FO.bool,nz]
    rw [IU4102.Native.rawTestDigit raw df g kd (.inl z),br,vd]
    exact ⟨fun e => IU4103.unique hd nw e,fun e => e ▸ nw⟩
  · rintro ⟨j,s⟩
    have g := raw.successor i j f df s
    obtain ⟨d,kd⟩ := IU4103.total g k.ok
    have nz' : ¬ IU4102.void i := fun z => z j ((s j).mpr (.inr rfl))
    have e : binaryDigit D I (coord r k n) = if M.mem n.v d then 1 else 0 := by
      unfold binaryDigit mask
      have rankEq : rank I (lo (coord r k n)) = i := by rw [coord,lo_cp,rank_spec inj ir]
      rw [rankEq,ite_eq_right nz',exactDatum raw inj ir df g kd,coord,hi_cp,hi_cp]
    rw [IU4102.Native.rawTestBit raw df kd s,e]
    change M.mem n.v d ↔ (if M.mem n.v d then 1 else (0 : N M)) = 1
    have e' : (0 : N M) ≠ 1 := (sn (0 : N M)).symm
    by_cases h : M.mem n.v d <;> simp [h,e']
  · intro l
    have g := raw.limit i f df l
    obtain ⟨d,kd⟩ := IU4103.total g k.ok
    have hd := (IU4103.typed g kd).2
    obtain ⟨w,nw⟩ := IU4103.total hd n.ok
    have vm := readDigit hd nw (IU4103.typed hd nw).2
    have dg : digit D I (coord r k n) = val M d n := by
      unfold digit
      rw [exactDatum raw inj ir df g kd,coord,hi_cp,hi_cp]
    rw [IU4102.Native.rawTestDigit raw df g kd (.inr l),dg,vm]
    exact ⟨fun e => IU4103.unique hd nw e,fun e => e ▸ nw⟩


/-- In the real physical slot layout these two streams distinguish
    all diagrams, including repeats and arbitrary empty edge rows. -/
theorem raw_payload_injective (HZ : IU4102.ZF M.obj) (hw : IU4102.omega M.omega)
    {a I B L D E : M.obj}
    (g : IU4102.graph I (IU4102.el a) (IU4102.el M.omega))
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y)
    (classes : ∀ n : N M, (M.mem n.v B ↔ BinaryClass a I n) ∧
      (M.mem n.v L ↔ LimitClass a I n))
    (bi : Unbounded B) (li : (∃ i, M.mem i a ∧ IU4102.lim i) → Unbounded L)
    (d : IU4102.Native.RawAddressData M.omega a D) (e : IU4102.Native.RawAddressData M.omega a E)
    (p : naturalPayload D I L = naturalPayload E I L)
    (q : binaryPayload D I B = binaryPayload E I B) : D = E := by
  apply IU4102.Native.rawCoordinatesSeparate HZ hw d e
  intro i k n m ia kw nw mw
  obtain ⟨r,ir⟩ := IU4103.total g ia
  let j : N M := ⟨r,(IU4103.typed g ir).2⟩
  let k' : N M := ⟨k,kw⟩
  let n' : N M := ⟨n,nw⟩
  let m' : N M := ⟨m,mw⟩
  have ⟨bc,lc⟩ := coordinate_class_at (r:=j) (k:=k') (n:=n') inj ia ir
  have dr := raw_readback (r:=j) (k:=k') (n:=n') (m:=m') HZ hw d inj ia ir
  have er := raw_readback (r:=j) (k:=k') (n:=n') (m:=m') HZ hw e inj ia ir
  have bits (h : ¬ IU4102.lim i) :
      binaryDigit D I (coord j k' n') = binaryDigit E I (coord j k' n') := by
    have b := (classes _).1.mpr (bc.mpr h)
    obtain ⟨u,bu⟩ := enum_onto bi b
    have v := congrArg (fun x : Real M => bit x u) q
    rw [binary_payload_bit,binary_payload_bit,bu] at v
    exact v
  by_cases z : IU4102.void i
  · rw [dr.1 z,er.1 z,bits (fun u => u.1 z)]
  by_cases s : ∃ l, IU4102.succ l i
  · rw [dr.2.1 s,er.2.1 s,bits (fun u => u.2 s)]
  have l : IU4102.lim i := ⟨z,s⟩
  have h := (classes _).2.mpr (lc.mpr l)
  obtain ⟨v,ev⟩ := enum_onto (li ⟨i,ia,l⟩) h
  have q' := congrFun p v
  change digit D I (enum L v) = digit E I (enum L v) at q'
  rw [ev] at q'
  rw [dr.2.2 l,er.2.2 l,q']

/-- On positive heights with no limit rank the genuine binary stream
    already distinguishes all original raw diagrams. -/
theorem raw_binary_injective (HZ : IU4102.ZF M.obj) (hw : IU4102.omega M.omega)
    {a I B D E : M.obj}
    (g : IU4102.graph I (IU4102.el a) (IU4102.el M.omega))
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y)
    (classes : ∀ n : N M, M.mem n.v B ↔ BinaryClass a I n)
    (bi : Unbounded B) (nl : ¬ ∃ i, M.mem i a ∧ IU4102.lim i)
    (d : IU4102.Native.RawAddressData M.omega a D) (e : IU4102.Native.RawAddressData M.omega a E)
    (p : binaryPayload D I B = binaryPayload E I B) : D = E := by
  apply IU4102.Native.rawCoordinatesSeparate HZ hw d e
  intro i k n m ia kw nw mw
  obtain ⟨r,ir⟩ := IU4103.total g ia
  let j : N M := ⟨r,(IU4103.typed g ir).2⟩
  let k' : N M := ⟨k,kw⟩
  let n' : N M := ⟨n,nw⟩
  let m' : N M := ⟨m,mw⟩
  have l : ¬ IU4102.lim i := fun h => nl ⟨i,ia,h⟩
  have ⟨bc,_⟩ := coordinate_class_at (r:=j) (k:=k') (n:=n') inj ia ir
  obtain ⟨u,bu⟩ := enum_onto bi ((classes _).mpr (bc.mpr l))
  have v := congrArg (fun x : Real M => bit x u) p
  rw [binary_payload_bit,binary_payload_bit,bu] at v
  have dr := raw_readback (r:=j) (k:=k') (n:=n') (m:=m') HZ hw d inj ia ir
  have er := raw_readback (r:=j) (k:=k') (n:=n') (m:=m') HZ hw e inj ia ir
  by_cases z : IU4102.void i
  · rw [dr.1 z,er.1 z,v]
  by_cases s : ∃ l, IU4102.succ l i
  · rw [dr.2.1 s,er.2.1 s,v]
  exact (l ⟨z,s⟩).elim

def payloadObject (D I B L : M.obj) :=
  M.ordered (graphOf (naturalPayload D I L)) (binaryPayload D I B).v

theorem payload_code {D I B L : Γ → M.obj} (dD : V A D) (dI : V A I)
    (dB : V A B) (dL : V A L) : V A (fun t => payloadObject (D t) (I t) (B t) (L t)) :=
  (natural_payload_code dD dI dL).graph.ord (binary_payload_code dD dI dB).v

/-- The actual carrier-to-mixed-stream graph is internal and injective.
    It keeps the precise original RawAddressData and original I. -/
theorem actual_payload_injection (HZ : IU4102.ZF M.obj) (hw : IU4102.omega M.omega)
    {a X I B L : M.obj}
    (g : IU4102.graph I (IU4102.el a) (IU4102.el M.omega))
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y)
    (classes : ∀ n : N M, (M.mem n.v B ↔ BinaryClass a I n) ∧
      (M.mem n.v L ↔ LimitClass a I n))
    (bi : Unbounded B) (li : (∃ i, M.mem i a ∧ IU4102.lim i) → Unbounded L)
    (raw : ∀ D, M.mem D X ↔ IU4102.Native.RawAddressData M.omega a D) :
    ∃ f, IU4102.graph f (IU4102.el X) (IU4101DenseMixed.Mixed M) ∧
      (∀ x y, IU4102.val f x y ↔ M.mem x X ∧ y = payloadObject x I B L) ∧
      ∀ x y z, IU4102.val f x z → IU4102.val f y z → x = y := by
  obtain ⟨f,hf,v⟩ := graph_exact X (P:=IU4101DenseMixed.Mixed M)
    (payload_code (V.root M) (V.const I) (V.const B) (V.const L)) (by
      intro x _
      refine ⟨_,_,rfl,?_,(M.power_spec _ _).mpr (binaryPayload x I B).sub⟩
      rw [(natural_payload_inside x I L).graph.fun_eq]
      exact (natural_payload_inside x I L).graph)
  refine ⟨f,hf,v,fun x y z xz yz => ?_⟩
  obtain ⟨xx,xp⟩ := (v x z).mp xz
  obtain ⟨yy,yp⟩ := (v y z).mp yz
  obtain ⟨s,t⟩ := op_inj (xp.symm.trans yp)
  have px := (natural_payload_inside x I L).graph.fun_eq
  have py := (natural_payload_inside y I L).graph.fun_eq
  exact raw_payload_injective HZ hw g inj classes bi li ((raw x).mp xx) ((raw y).mp yy)
    (px.symm.trans (by rw [s]; exact py)) (Real.ext t)



def position (S : M.obj) (k : N M) :=
  pick 0 (fun j => enum S j = k)

theorem position_code {S : Γ → M.obj} (dS : V A S) {k : Γ → N M} (dk : Num A k) :
    Num A (fun t => position (S t) (k t)) :=
  Num.pick (r:=fun t j => enum (S t) j = k t)
    ((enum_code dS.up (Num.norm (V.last A))).eq dk.up)

theorem position_enum {S : M.obj} (h : Unbounded S) (i : N M) :
    position S (enum S i) = i :=
  pick_spec rfl (fun _ e => enum_injective h e)

def graphSet (S : M.obj) (f : M.obj → M.obj) :=
  pick M.empty (fun G => ∀ p, M.mem p G ↔ ∃ x, M.mem x S ∧ p = M.ordered x (f x))

/-- One genuine model function graph built by Replacement. -/
theorem built_graph (S : M.obj) {f : M.obj → M.obj} (df : V (base M) f)
    {P : M.obj → Prop} (pf : ∀ x, M.mem x S → P (f x)) :
    IU4102.graph (graphSet S f) (IU4102.el S) P ∧
      ∀ x y, IU4102.val (graphSet S f) x y ↔ M.mem x S ∧ y = f x := by
  obtain ⟨G,h⟩ := replace S ((V.root M).ord df)
  have e : graphSet S f = G := pick_spec h (fun Y hY => M.ext _ _ fun p => (hY p).trans (h p).symm)
  rw [e]
  have v (x y : M.obj) : IU4102.val G x y ↔ M.mem x S ∧ y = f x := by
    rw [val_iff]
    change M.mem (M.ordered x y) G ↔ _
    rw [h]
    exact ⟨by rintro ⟨z,hz,p⟩; obtain ⟨rfl,rfl⟩ := op_inj p; exact ⟨hz,rfl⟩,
      fun ⟨hx,hy⟩ => ⟨x,hx,by rw [hy]⟩⟩
  refine ⟨⟨?_,fun x h => ⟨f x,fun y => (v x y).trans (and_iff_right h)⟩⟩,v⟩
  intro p hp
  obtain ⟨x,hx,rfl⟩ := (h p).mp hp
  exact ⟨x,f x,hx,pf x hx,(pair_iff _ _ _).mpr rfl⟩

theorem graphSet_code {S : Γ → M.obj} (dS : V A S) {f : Γ → M.obj → M.obj}
    (df : V A.up (fun t => f t.1 t.2)) : V A (fun t => graphSet (S t) (f t)) := by
  unfold graphSet
  apply V.pick
  · exact V.const _
  apply D.all
  apply D.iff
  · exact (V.last A.up).mem (V.last A).up
  · apply D.ex
    let x := V.last A.up.up
    have d : V A.up.up.up (fun t => f t.1.1.1 t.2) := by
      apply V.pull (B:=A.up.up.up) (r:=fun (t : ((Γ × M.obj) × M.obj) × M.obj) => (t.1.1.1,t.2)) df
      intro g h
      rcases h with rfl|⟨b,hb,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨_,.inr ⟨_,.inr ⟨b,hb,rfl⟩,rfl⟩,rfl⟩
    exact (x.mem dS.up.up.up).and ((V.last A.up).up.eq (x.ord d))

private theorem v_cond {p : Γ → Prop} (dp : D A p) [DecidablePred p]
    {f g : Γ → M.obj} (df : V A f) (dg : V A g) :
    V A (fun a => if p a then f a else g a) :=
  V.spec (r:=fun a x => (p a ∧ x = f a) ∨ (¬ p a ∧ x = g a)) ((dp.up.and df).or (dp.up.neg.and dg)) (fun a x => by by_cases h : p a <;> simp [h])

def idx (I i : M.obj) := asN M (read M I i)

private theorem idx_code {I i : Γ → M.obj} (dI : V A I) (di : V A i) :
    Num A (fun t => idx (I t) (i t)) := Num.norm (dI.rd di)

def writeBit (I B : M.obj) (b : Real M) (i : M.obj) (k n : N M) :=
  bit b (position B (coord (idx I i) k n))

def writeNat (I L f i : M.obj) (k n : N M) :=
  val M f (position L (coord (idx I i) k n))

private theorem writeBit_code {I B i : Γ → M.obj} (dI : V A I) (dB : V A B)
    (di : V A i) {b : Γ → Real M} (db : RV A b) {k n : Γ → N M} (dk : Num A k) (dn : Num A n) :
    Num A (fun t => writeBit (I t) (B t) (b t) (i t) (k t) (n t)) :=
  db.bit.call (position_code dB ((idx_code dI di).cp (dk.cp dn)))

private theorem writeNat_code {I L f i : Γ → M.obj} (dI : V A I) (dL : V A L)
    (df : V A f) (di : V A i) {k n : Γ → N M} (dk : Num A k) (dn : Num A n) :
    Num A (fun t => writeNat (I t) (L t) (f t) (i t) (k t) (n t)) :=
  (FnV.rd df).call (position_code dL ((idx_code dI di).cp (dk.cp dn)))

private theorem bitStream (I B i : M.obj) (b : Real M) (k : N M) :
    Inside (writeBit I B b i k) :=
  graph_exists (writeBit_code (V.const I) (V.const B) (V.const i) (RV.const b) (Num.const k)
    (Num.norm (V.root M)))

private theorem digitStream (I L f i : M.obj) (k : N M) :
    Inside (writeNat I L f i k) :=
  graph_exists (writeNat_code (V.const I) (V.const L) (V.const f) (V.const i) (Num.const k)
    (Num.norm (V.root M)))

/-- Physical zero rows are model graphs of 0/1, successor rows are
    real mask subsets, and limit rows are numerical path graphs. -/
def rebuiltDatum (I B L f : M.obj) (b : Real M) (i : M.obj) (k : N M) :=
  if IU4102.lim i then graphOf (writeNat I L f i k)
  else if IU4102.void i then graphOf (writeBit I B b i k)
  else (tape (writeBit I B b i k)).v

theorem rebuiltDatum_code {I B L f i : Γ → M.obj} (dI : V A I) (dB : V A B)
    (dL : V A L) (df : V A f) {b : Γ → Real M} (db : RV A b) (di : V A i)
    {k : Γ → N M} (dk : Num A k) :
    V A (fun t => rebuiltDatum (I t) (B t) (L t) (f t) (b t) (i t) (k t)) := by
  let n := Num.norm (V.last A)
  let N : FnV A (fun t => writeNat (I t) (L t) (f t) (i t) (k t)) :=
    writeNat_code dI.up dL.up df.up di.up dk.up n
  let Z : FnV A (fun t => writeBit (I t) (B t) (b t) (i t) (k t)) :=
    writeBit_code dI.up dB.up di.up db.up dk.up n
  exact v_cond (limit_code di) N.graph (v_cond (zero_code di) Z.graph Z.tape.v)

def rebuiltRoster (I B L f : M.obj) (b : Real M) (i : M.obj) :=
  graphSet M.omega (fun k => rebuiltDatum I B L f b i (asN M k))

theorem rebuiltRoster_code {I B L f i : Γ → M.obj} (dI : V A I) (dB : V A B)
    (dL : V A L) (df : V A f) {b : Γ → Real M} (db : RV A b) (di : V A i) :
    V A (fun t => rebuiltRoster (I t) (B t) (L t) (f t) (b t) (i t)) :=
  graphSet_code (V.const M.omega)
    (rebuiltDatum_code dI.up dB.up dL.up df.up db.up di.up (Num.norm (V.last A)))

def rebuild (a I B L f : M.obj) (b : Real M) :=
  graphSet a (rebuiltRoster I B L f b)

theorem rebuild_code {a I B L f : Γ → M.obj} (da : V A a) (dI : V A I) (dB : V A B)
    (dL : V A L) (df : V A f) {b : Γ → Real M} (db : RV A b) :
    V A (fun t => rebuild (a t) (I t) (B t) (L t) (f t) (b t)) :=
  graphSet_code da (rebuiltRoster_code dI.up dB.up dL.up df.up db.up (V.last A))

private theorem old_function {p : Fn M} (hp : Inside p) {P : M.obj → Prop}
    (hP : ∀ i, P (p i).v) : IU4102.graph (graphOf p) (IU4102.el M.omega) P := by
  let G := hp.graph
  have ng := (numeric_play_iff (graphOf p)).mpr (G.fun_eq.symm ▸ G)
  refine ⟨fun z hz => ?_,ng.2⟩
  obtain ⟨i,rfl⟩ := (G z).mp hz
  exact ⟨i.v,(p i).v,i.ok,hP i,(pair_iff _ _ _).mpr rfl⟩

private theorem one_bits (M : Model.{u}) : IU4102.Native.Bits (1 : N M).v :=
  .inr ⟨M.empty,M.empty_spec,fun z => IU633FO.succMem (M:=M) (i:=(0 : N M)) (x:=z)⟩

theorem rebuild_family (a I B L f : M.obj) (b : Real M) :
    IU4102.fam (rebuild a I B L f b) (IU4102.el a) ∧
      ∀ i T, IU4102.val (rebuild a I B L f b) i T ↔ M.mem i a ∧ T = rebuiltRoster I B L f b i :=
  built_graph a (rebuiltRoster_code (V.const I) (V.const B) (V.const L) (V.const f) (RV.const b) (V.root M))
    (fun _ _ => True.intro)

private theorem rebuiltRoster_shape (I B L f i : M.obj) (b : Real M) {Q : M.obj → Prop}
    (h : ∀ k : N M, Q (rebuiltDatum I B L f b i k)) :
    IU4102.graph (rebuiltRoster I B L f b i) (IU4102.el M.omega) Q ∧
      ∀ k : N M, ∀ d, IU4102.val (rebuiltRoster I B L f b i) k.v d ↔ d = rebuiltDatum I B L f b i k := by
  obtain ⟨g,e⟩ := built_graph M.omega (rebuiltDatum_code (V.const I) (V.const B) (V.const L)
    (V.const f) (RV.const b) (V.const i) (Num.norm (V.root M))) (fun k _ => h (asN M k))
  exact ⟨g,fun k d => by unfold rebuiltRoster; rw [e,asN_v,and_iff_right k.ok]⟩

theorem rebuilt_maps (a I B L f : M.obj) (b : Real M) :
    IU4102.Native.RawAddressData M.omega a (rebuild a I B L f b) := by
  refine ⟨(rebuild_family a I B L f b).1,?_,?_,?_⟩
  · intro i T it iz
    obtain ⟨_,rfl⟩ := ((rebuild_family a I B L f b).2 _ _).mp it
    refine (rebuiltRoster_shape I B L f i b (fun k => ?_)).1
    unfold rebuiltDatum
    rw [ite_eq_right (fun l => l.1 iz),ite_eq_left iz]
    exact old_function (bitStream I B i b k) (fun n => by
      unfold writeBit bit
      split
      · exact one_bits M
      · exact .inl M.empty_spec)
  · intro i j T it sj
    obtain ⟨_,rfl⟩ := ((rebuild_family a I B L f b).2 _ _).mp it
    refine (rebuiltRoster_shape I B L f i b (fun k => ?_)).1
    unfold rebuiltDatum
    rw [ite_eq_right (fun l => l.2 ⟨j,sj⟩),ite_eq_right (fun z => z j ((sj j).mpr (.inr rfl)))]
    exact (tape (writeBit I B b i k)).sub
  · intro i T it li
    obtain ⟨_,rfl⟩ := ((rebuild_family a I B L f b).2 _ _).mp it
    refine (rebuiltRoster_shape I B L f i b (fun k => ?_)).1
    unfold rebuiltDatum
    rw [ite_eq_left li]
    exact old_function (digitStream I L f i k) (fun n => (writeNat I L f i k n).ok)



private theorem coord_split (n : N M) :
    coord (lo n) (lo (hi n)) (hi (hi n)) = n := by
  unfold coord
  rw [IU4101DenseMixed.pair_split,IU4101DenseMixed.pair_split]

theorem rebuilt_cell {a I B L f i : M.obj} {b : Real M} {r k n : N M}
    (ia : M.mem i a)
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y)
    (ir : IU4102.val I i r.v) :
    datum (rebuild a I B L f b) I (coord r k n) =
      rebuiltDatum I B L f b i k := by
  have di := ((rebuild_family a I B L f b).2 _ _).mpr ⟨ia,rfl⟩
  obtain ⟨g,e⟩ := rebuiltRoster_shape I B L f i b (Q:=fun _ => True) (fun _ => trivial)
  exact exactDatum (rebuilt_maps a I B L f b) inj ir di g ((e k _).mpr rfl)

/-- Prescribed arbitrary internal numerical payloads read back exactly
    from the reconstructed physical limit rows. -/
theorem rebuilt_natural {a I B L f : M.obj} (b : Real M)
    (ig : IU4102.graph I (IU4102.el a) (IU4102.el M.omega))
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y)
    (li : Unbounded L) (l : ∀ n : N M, M.mem n.v L ↔ LimitClass a I n) :
    naturalPayload (rebuild a I B L f b) I L = val M f := by
  funext j
  obtain ⟨i,ia,ir,il⟩ := (l _).mp (enum_mem li j)
  let v := enum L j
  let r := lo v
  let k := lo (hi v)
  let n := hi (hi v)
  have e : coord r k n = v := coord_split v
  have g : idx I i = r := by unfold idx; rw [read_old ig ir,asN_v]
  change val M (datum (rebuild a I B L f b) I v) n = val M f j
  rw [←e,rebuilt_cell ia inj ir]
  unfold rebuiltDatum
  rw [ite_eq_left il,(digitStream I L f i k).graph.fun_eq]
  unfold writeNat
  rw [g,e,position_enum li j]

/-- Prescribed arbitrary internal binary payloads read back exactly,
    including every absent successor mask. No limit coordinate is
    needed for this half of the physical isomorphism. -/
theorem rebuilt_binary {a I B L f : M.obj} (b : Real M)
    (ig : IU4102.graph I (IU4102.el a) (IU4102.el M.omega))
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y)
    (bi : Unbounded B) (l : ∀ n : N M, M.mem n.v B ↔ BinaryClass a I n) :
    binaryPayload (rebuild a I B L f b) I B = b := by
  apply Real.by_bit
  intro j
  rw [binary_payload_bit]
  obtain ⟨i,ia,ir,il⟩ := (l _).mp (enum_mem bi j)
  let v := enum B j
  let r := lo v
  let k := lo (hi v)
  let n := hi (hi v)
  have e : coord r k n = v := coord_split v
  have g : idx I i = r := by unfold idx; rw [read_old ig ir,asN_v]
  have r' : rank I (lo v) = i := rank_spec inj ir
  have d : datum (rebuild a I B L f b) I v = rebuiltDatum I B L f b i k := by
    rw [←e,rebuilt_cell ia inj ir]
  have wb : writeBit I B b i k n = bit b j := by
    unfold writeBit
    rw [g,e,position_enum bi j]
  unfold binaryDigit
  rw [r']
  by_cases z : IU4102.void i
  · rw [ite_eq_left z]
    unfold digit
    change IU823FO.bool (val M (datum (rebuild a I B L f b) I v) n) = bit b j
    rw [d]
    unfold rebuiltDatum
    rw [ite_eq_right il,ite_eq_left z,(bitStream I B i b k).graph.fun_eq,wb,bit_bool]
  · rw [ite_eq_right z]
    unfold mask
    change (if M.mem n.v (datum (rebuild a I B L f b) I v) then 1 else 0) = bit b j
    rw [d]
    unfold rebuiltDatum
    rw [ite_eq_right il,ite_eq_right z]
    change bit (tape (writeBit I B b i k)) n = bit b j
    rw [(bitStream I B i b k).bit_tape,wb,bit_bool]

/-- Actual physical addressed raw carrier is internally bijective to
    the mixed stream product whenever a nonzero limit occurs below a.
    Raw graph rows are constructed, not assumed in the reverse map. -/
theorem actual_mixed_payload_bijection (HZ : IU4102.ZF M.obj) (hw : IU4102.omega M.omega)
    {a X I B L : M.obj}
    (g : IU4102.graph I (IU4102.el a) (IU4102.el M.omega))
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y)
    (classes : ∀ n : N M, (M.mem n.v B ↔ BinaryClass a I n) ∧
      (M.mem n.v L ↔ LimitClass a I n))
    (bi : Unbounded B) (li : Unbounded L)
    (raw : ∀ D, M.mem D X ↔ IU4102.Native.RawAddressData M.omega a D) :
    ∃ f, IU4102.graph f (IU4102.el X) (IU4101DenseMixed.Mixed M) ∧
      (∀ x y, IU4102.val f x y ↔ M.mem x X ∧ y = payloadObject x I B L) ∧
      (∀ x y z, IU4102.val f x z → IU4102.val f y z → x = y) ∧
      ∀ z, IU4101DenseMixed.Mixed M z → ∃ x, IU4102.val f x z := by
  obtain ⟨f,gf,ef,one⟩ := actual_payload_injection HZ hw g inj classes bi (fun _ => li) raw
  refine ⟨f,gf,ef,one,?_⟩
  rintro z ⟨p,b,rfl,pG,bK⟩
  let b' : Real M := ⟨b,(M.power_spec _ _).mp bK⟩
  let x := rebuild a I B L p b'
  refine ⟨x,(ef _ _).mpr ⟨(raw x).mpr (rebuilt_maps a I B L p b'),?_⟩⟩
  unfold payloadObject
  rw [rebuilt_natural b' g inj li (fun n => (classes n).2),
      rebuilt_binary b' g inj bi (fun n => (classes n).1),
      (Inside.graph ⟨_,pG⟩).eq pG]

/-- At positive heights without a limit the exact same construction
    gives a direct binary graph bijection onto actual internal Cantor. -/
theorem actual_binary_payload_bijection (HZ : IU4102.ZF M.obj) (hw : IU4102.omega M.omega)
    {a X I B : M.obj} (g : IU4102.graph I (IU4102.el a) (IU4102.el M.omega))
    (inj : ∀ x y z, IU4102.val I x z → IU4102.val I y z → x = y)
    (classes : ∀ n : N M, M.mem n.v B ↔ BinaryClass a I n)
    (bi : Unbounded B) (nl : ¬ ∃ i, M.mem i a ∧ IU4102.lim i)
    (raw : ∀ D, M.mem D X ↔ IU4102.Native.RawAddressData M.omega a D) :
    ∃ f, IU4102.graph f (IU4102.el X) (IU4102.el (InvariantsUniversality.Chapter6.InternalJ.cantor M)) ∧
      (∀ x y, IU4102.val f x y ↔ M.mem x X ∧ y = (binaryPayload x I B).v) ∧
      (∀ x y z, IU4102.val f x z → IU4102.val f y z → x = y) ∧
      ∀ z, M.mem z (InvariantsUniversality.Chapter6.InternalJ.cantor M) → ∃ x, IU4102.val f x z := by
  obtain ⟨f,gf,ef⟩ := graph_exact X (P:=IU4102.el (InvariantsUniversality.Chapter6.InternalJ.cantor M))
    (binary_payload_code (V.root M) (V.const I) (V.const B)).v (fun x _ =>
      (M.power_spec _ _).mpr (binaryPayload x I B).sub)
  refine ⟨f,gf,ef,?_,?_⟩
  · intro x y z vx vy
    obtain ⟨hx,vx'⟩ := (ef x z).mp vx
    obtain ⟨hy,vy'⟩ := (ef y z).mp vy
    exact raw_binary_injective HZ hw g inj classes bi nl ((raw x).mp hx) ((raw y).mp hy)
      (Real.ext (vx'.symm.trans vy'))
  · intro z hz
    let b : Real M := ⟨z,(M.power_spec _ _).mp hz⟩
    let x := rebuild a I B M.empty M.empty b
    refine ⟨x,(ef _ _).mpr ⟨(raw _).mpr (rebuilt_maps a I B M.empty M.empty b),?_⟩⟩
    rw [rebuilt_binary b g inj bi classes]


end IU4101RawPayload
