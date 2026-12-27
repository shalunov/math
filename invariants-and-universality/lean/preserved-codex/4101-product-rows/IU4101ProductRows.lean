import IU4101TargetRows
import IU4102FunctionalRecursion

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift Classical
open InvariantsUniversality.Chapter6.InternalJ IU4101RawPayload IU4101DenseMixed IU4101TargetRows
noncomputable section
namespace IU4101ProductRows
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

structure CantorMap (P : M.obj → Prop) (F : M.obj) : Prop where
  graph : IU4102.graph F P (IU4102.el (cantor M))
  inj : ∀ x y z, IU4102.val F x z → IU4102.val F y z → x = y
  onto : ∀ z, M.mem z (cantor M) → ∃ x, IU4102.val F x z

def Roster (P : N M → M.obj → Prop) (x : M.obj) :=
  IU4102.fam x (IU4102.el M.omega) ∧ ∀ i : N M, ∀ y, IU4102.val x i.v y → P i y

def column (x : Real M) (i : N M) := tape (fun j => bit x (cp i j))

theorem column_code {x : Γ → Real M} (dx : RV A x) {i : Γ → N M} (di : Num A i) :
    RV A (fun t => column (x t) (i t)) :=
  (show FnV A (fun t j => bit (x t) (cp (i t) j)) from
    dx.up.bit.call (di.up.cp (Num.norm (V.last A)))).tape

theorem column_bit (x : Real M) (i j : N M) : bit (column x i) j = bit x (cp i j) := by
  have h : Inside (fun j => bit x (cp i j)) := graph_exists
    ((RV.const x).bit.call ((Num.const i).cp (Num.norm (V.root M))))
  unfold column
  rw [h.bit_tape,bit_bool]

def decodedSlot (K : M.obj) (x : Real M) (i : N M) :=
  backRead (read M K i.v) (column x i).v

def decodedProduct (K : M.obj) (x : Real M) :=
  graphSet M.omega (fun i => decodedSlot K x (asN M i))

theorem decodedSlot_code {K : Γ → M.obj} (dK : V A K) {x : Γ → Real M} (dx : RV A x)
    {i : Γ → N M} (di : Num A i) : V A (fun t => decodedSlot (K t) (x t) (i t)) :=
  backRead_code (dK.rd di.v) (column_code dx di).v

theorem decoded_product_code {K : Γ → M.obj} (dK : V A K) {x : Γ → Real M} (dx : RV A x) :
    V A (fun t => decodedProduct (K t) (x t)) :=
  graphSet_code (V.const M.omega) (decodedSlot_code dK.up dx.up (Num.norm (V.last A)))

def encodedSlot (K y : M.obj) (i : N M) :=
  view M (read M (read M K i.v) (read M y i.v))

def encodedProduct (K y : M.obj) :=
  tape (fun j => bit (encodedSlot K y (lo j)) (hi j))

theorem encodedSlot_code {K y : Γ → M.obj} (dK : V A K) (dy : V A y)
    {i : Γ → N M} (di : Num A i) : RV A (fun t => encodedSlot (K t) (y t) (i t)) :=
  RV.view ((dK.rd di.v).rd (dy.rd di.v))

theorem encoded_product_code {K y : Γ → M.obj} (dK : V A K) (dy : V A y) :
    RV A (fun t => encodedProduct (K t) (y t)) := by
  apply FnV.tape
  let j := Num.norm (V.last A)
  exact (encodedSlot_code dK.up dy.up j.lo).bit.call j.hi

theorem encoded_product_bit (K y : M.obj) (i j : N M) :
    bit (encodedProduct K y) (cp i j) = bit (encodedSlot K y i) j := by
  let k := Num.norm (V.root M)
  have h : Inside (fun k => bit (encodedSlot K y (lo k)) (hi k)) :=
    graph_exists ((encodedSlot_code (V.const K) (V.const y) k.lo).bit.call k.hi)
  unfold encodedProduct
  rw [h.bit_tape,lo_cp,hi_cp,bit_bool]

theorem column_encode (K y : M.obj) (i : N M) :
    column (encodedProduct K y) i = encodedSlot K y i :=
  Real.by_bit (fun j => (column_bit _ _ j).trans (encoded_product_bit _ _ _ j))

private theorem decodeSlot_val {P : M.obj → Prop} {K : M.obj} {i : N M} (x : Real M)
    (h : CantorMap P (read M K i.v)) :
    IU4102.val (read M K i.v) (decodedSlot K x i) (column x i).v := by
  obtain ⟨v,hv⟩ := h.onto _ ((M.power_spec _ _).mpr (column x i).sub)
  have e : decodedSlot K x i = v := pick_spec ((val_iff _ _ _).mp hv)
    (fun y u => h.inj _ _ _ ((val_iff _ _ _).mpr u) hv)
  rwa [e]

theorem decodedProduct_roster {P : N M → M.obj → Prop} {K : M.obj} (x : Real M)
    (h : ∀ i, CantorMap (P i) (read M K i.v)) :
    Roster P (decodedProduct K x) ∧
      ∀ i : N M, read M (decodedProduct K x) i.v = decodedSlot K x i := by
  obtain ⟨g,e⟩ := built_graph M.omega (P:=fun _ => True)
    (decodedSlot_code (V.const K) (RV.const x) (Num.norm (V.root M))) (fun _ _ => trivial)
  refine ⟨⟨g,fun i y v => ?_⟩,fun i => ?_⟩
  · change IU4102.val (graphSet M.omega fun k => decodedSlot K x (asN M k)) i.v y at v
    obtain ⟨_,rfl⟩ := (e _ _).mp v
    rw [asN_v]
    exact (IU4103.typed (h i).graph (decodeSlot_val x (h i))).1
  · change read M (graphSet M.omega fun k => decodedSlot K x (asN M k)) i.v = _
    apply read_old g
    exact (e _ _).mpr ⟨i.ok,by rw [asN_v]⟩

theorem encode_decode_product {P : N M → M.obj → Prop} {K : M.obj} (x : Real M)
    (h : ∀ i, CantorMap (P i) (read M K i.v)) :
    encodedProduct K (decodedProduct K x) = x := by
  apply Real.by_bit
  intro n
  obtain ⟨i,j,rfl⟩ := pairing_onto n
  rw [encoded_product_bit]
  have e : encodedSlot K (decodedProduct K x) i = column x i := by
    unfold encodedSlot
    rw [(decodedProduct_roster x h).2 i,read_old (h i).graph (decodeSlot_val x (h i)),view_eq]
  rw [e,column_bit]

theorem decode_encode_product (HZ : IU4102.ZF M.obj)
    {P : N M → M.obj → Prop} {K x : M.obj} (p : Roster P x)
    (h : ∀ i, CantorMap (P i) (read M K i.v)) :
    decodedProduct K (encodedProduct K x) = x := by
  let y := encodedProduct K x
  let g := decodedProduct_roster y h
  apply old_graph_eq_read HZ g.1.1 p.1
  intro k hk
  let i : N M := ⟨k,hk⟩
  have d := p.2 i _ (legal_read_old p.1 hk)
  have e := legal_read_old (h i).graph d
  have z := (IU4103.typed (h i).graph e).2
  let r : Real M := ⟨_,(M.power_spec _ _).mp z⟩
  have q : column y i = r := (column_encode _ _ _).trans (view_eq r)
  have v₀ := decodeSlot_val y (h i)
  rw [q] at v₀
  exact (g.2 i).trans ((h i).inj _ _ _ v₀ e)

/-- Genuine internally indexed Cantor product from the literal slot
    maps. This step handles all countably many different child rows,
    not only an externally indexed or constant product. -/
theorem cantor_product (HZ : IU4102.ZF M.obj)
    {P : N M → M.obj → Prop} {Y K : M.obj}
    (y : ∀ x, M.mem x Y ↔ Roster P x)
    (h : ∀ i, CantorMap (P i) (read M K i.v)) :
    CantorMap (IU4102.el Y) (graphSet Y (fun x => (encodedProduct K x).v)) := by
  obtain ⟨g,e⟩ := built_graph Y (P:=IU4102.el (cantor M)) (encoded_product_code (V.const K) (V.root M)).v
    (fun x _ => (M.power_spec _ _).mpr (encodedProduct K x).sub)
  refine ⟨g,?_,?_⟩
  · intro x x' z xz xz'
    obtain ⟨hx,u⟩ := (e _ _).mp xz
    obtain ⟨hx',v⟩ := (e _ _).mp xz'
    have eq : encodedProduct K x = encodedProduct K x' := Real.ext (u.symm.trans v)
    exact (decode_encode_product HZ ((y _).mp hx) h).symm.trans
      ((congrArg (decodedProduct K) eq).trans (decode_encode_product HZ ((y _).mp hx') h))
  · intro z hz
    let x : Real M := ⟨z,(M.power_spec _ _).mp hz⟩
    exact ⟨decodedProduct K x,(e _ _).mpr ⟨(y _).mpr (decodedProduct_roster x h).1,
      (congrArg Real.v (encode_decode_product x h)).symm⟩⟩


open IU4102.Native

def reify : IU16410.Formula → IU4102.F
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .bot => .bot
  | .imp p q => .imp (reify p) (reify q)
  | .all p => .all (reify p)

theorem reify_correct (φ : IU16410.Formula) (s : Nat → M.obj) :
    IU4102.sat (reify φ) s ↔ φ.holds M.mem s := by
  induction φ generalizing s with
  | eq => rfl
  | mem => rfl
  | bot => rfl
  | imp p q hp hq => exact imp_congr (hp _) (hq _)
  | all p hp => exact forall_congr' (fun x => hp (IU16410.push x s))

/-- Compile one three-place same-model definable graph to the original
    ordinal recursion syntax, including the precise assignment order. -/
theorem compile_stage {q : (M.obj × M.obj) × M.obj → Prop}
    (d : D (base M).up.up q) :
    ∃ p s, ∀ i R y : M.obj, FuncStep p s i R y ↔ q ((i,R),y) := by
  obtain ⟨l,u,h⟩ := d
  let f (v : (M.obj × M.obj) × M.obj → M.obj) (R : M.obj) := v ((M.empty,R),M.empty)
  have fv : ∀ t ∈ l.map f, (base M).var t := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    rcases u v hv with rfl|⟨w,hw,rfl⟩
    · exact (base M).param _
    · rcases hw with rfl|⟨k,hk,rfl⟩
      · exact .inl rfl
      · exact (base M).param (k M.empty)
  obtain ⟨s,hs⟩ := extract (l.map f) fv
  let a := fun n (t : (M.obj × M.obj) × M.obj) =>
    IU16410.push t.2 (IU16410.push t.1.1 (IU16410.push t.1.2 s)) n
  have abr (v : (M.obj × M.obj) × M.obj → M.obj) (hv : v ∈ l) :
      ∃ n, a n = v := by
    rcases u v hv with rfl|⟨w,hw,rfl⟩
    · exact ⟨0,rfl⟩
    · rcases hw with rfl|⟨k,hk,rfl⟩
      · exact ⟨2,rfl⟩
      · rcases hk with rfl|⟨z,rfl⟩
        · exact ⟨1,rfl⟩
        · obtain ⟨n,e⟩ := hs _ (List.mem_map.mpr ⟨_,hv,rfl⟩)
          cases n with
          | zero =>
            have hz : (fun R : M.obj => R) = fun _ => z := e
            exact ⟨2,funext (fun t => congrFun hz t.1.2)⟩
          | succ n =>
            have hz : (fun _ : M.obj => s n) = fun _ => z := e
            exact ⟨n+3,funext (fun t => congrFun hz t.1.2)⟩
  obtain ⟨φ,g⟩ := h id a abr
  exact ⟨reify φ,s,fun i R y => (reify_correct φ (a · ((i,R),y))).trans (g ((i,R),y))⟩

private theorem old_succ_code {i j : Γ → M.obj} (di : V A i) (dj : V A j) :
    D A (fun t => IU4102.succ (j t) (i t)) := by
  let s := fun n => if n = 0 then j else i
  have ds (n : Nat) : V A (s n) := by unfold s; split <;> assumption
  exact (IU4101RawCoordinates.of_formula (IU4103.succF 0 1) ds).congr
    (fun t => by simpa [s] using IU4103.succS (fun n => s n t) 0 1)

def predecessor (i : M.obj) :=
  pick M.empty (fun j => IU4102.succ j i)

private theorem predecessor_code {i : Γ → M.obj} (di : V A i) :
    V A (fun t => predecessor (i t)) :=
  V.pick (r:=fun t j => IU4102.succ j (i t)) (V.const M.empty) (old_succ_code di.up (V.last A))

def childRank (L i : M.obj) (k : N M) :=
  if IU4102.lim i then read M (read M L i) k.v else predecessor i

private theorem v_cond {p : Γ → Prop} (dp : D A p) [DecidablePred p]
    {f g : Γ → M.obj} (df : V A f) (dg : V A g) :
    V A (fun t => if p t then f t else g t) :=
  V.spec (r:=fun a x => (p a ∧ x = f a) ∨ (¬ p a ∧ x = g a))
    ((dp.up.and df).or (dp.up.neg.and dg)) (fun a x => by by_cases h : p a <;> simp [h])

theorem childRank_code {L i : Γ → M.obj} (dL : V A L) (di : V A i) {k : Γ → N M} (dk : Num A k) :
    V A (fun t => childRank (L t) (i t) (k t)) :=
  v_cond (IU4101RawCoordinates.limit_code di) ((dL.rd di).rd dk.v) (predecessor_code di)

theorem childRank_succ (H : IU4102.ZF M.obj) {L i j : M.obj} (s : IU4102.succ j i) (k : N M) :
    childRank L i k = j := by
  unfold childRank predecessor
  rw [ite_eq_right (fun l => l.2 ⟨j,s⟩)]
  exact pick_spec s (fun _ u => IU4101.succUniq H u s)

theorem childRank_limit {a L i : M.obj} (lad : IU4102.ladder M.omega a L)
    (l : IU4102.lim i)
    (slots : ∀ k, IU4102.Native.LadderDomain L i k ↔ M.mem k M.omega) (k : N M) :
    IU4102.rel L i k.v (childRank L i k) ∧ M.mem (childRank L i k) i := by
  obtain ⟨j,f,lf,kj⟩ := (slots k.v).mpr k.ok
  have v : childRank L i k = j := by
    unfold childRank
    rw [ite_eq_left l,read_old lad.1 lf]
    rcases lad.2 i f lf with ⟨gf,_⟩|⟨gf,_⟩
    · exact read_old gf kj
    · exact read_old gf kj
  rw [v]
  refine ⟨⟨f,lf,kj⟩,?_⟩
  rcases lad.2 i f lf with ⟨g,_⟩|⟨g,_⟩ <;> exact (IU4103.typed g kj).2

def childMaps (L i R : M.obj) :=
  graphSet M.omega (fun z => read M R (childRank L i (asN M z)))

theorem childMaps_code {L i R : Γ → M.obj} (dL : V A L) (di : V A i) (dR : V A R) :
    V A (fun t => childMaps (L t) (i t) (R t)) :=
  graphSet_code (V.const M.omega) (dR.up.rd (childRank_code dL.up di.up (Num.norm (V.last A))))

theorem childMaps_read (L i R : M.obj) (k : N M) :
    read M (childMaps L i R) k.v = read M R (childRank L i k) := by
  unfold childMaps
  obtain ⟨g,e⟩ := built_graph M.omega (P:=fun _ => True)
    ((V.const R).rd (childRank_code (V.const L) (V.const i) (Num.norm (V.root M)))) (fun _ _ => trivial)
  apply read_old g
  exact (e _ _).mpr ⟨k.ok,by rw [asN_v]⟩

/-- The successor/limit row literally is the dependent countable
    product of corresponding earlier rows in the same tower. -/
theorem nonzero_row (HZ : IU4102.ZF M.obj) {a L C E Q i : M.obj}
    (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (il : IU4102.le i a) (nz : ¬ IU4102.void i)
    (slots : IU4102.lim i → ∀ k, LadderDomain L i k ↔ M.mem k M.omega) (x : M.obj) :
    IU4102.row C i x ↔ Roster (fun k => IU4102.row C (childRank L i k)) x := by
  rw [(tw.2.2.2 _ il).1]
  unfold IU4102.code
  by_cases l : IU4102.lim i
  · constructor
    · rintro (⟨z,_⟩|⟨j,s,_⟩|⟨_,g,h⟩)
      · exact (nz z).elim
      · exact (l.2 ⟨j,s⟩).elim
      · refine ⟨?_,fun k y yy => h _ _ _ (childRank_limit lad l (slots l) k).1 yy⟩
        exact ⟨fun p hp => let ⟨k,y,kp,_,v⟩ := g.1 p hp
          ⟨k,y,(slots l k).mp kp,trivial,v⟩,fun k hk => g.2 k ((slots l k).mpr hk)⟩
    · rintro ⟨g,h⟩
      refine .inr (.inr ⟨l,?_,?_⟩)
      · exact ⟨fun p hp => let ⟨k,y,kp,_,v⟩ := g.1 p hp
          ⟨k,y,(slots l k).mpr kp,trivial,v⟩,fun k hk => g.2 k ((slots l k).mp hk)⟩
      · intro k j y T v
        let q : N M := ⟨k,(slots l k).mp ⟨j,T⟩⟩
        obtain ⟨f,lf,fj⟩ := T
        have rc : childRank L i q = j := by
          unfold childRank
          rw [ite_eq_left l,read_old lad.1 lf]
          rcases lad.2 i f lf with ⟨gf,_⟩|⟨gf,_⟩ <;> exact read_old gf fj
        exact rc ▸ h q y v
  · have ex : ∃ j, IU4102.succ j i := Classical.byContradiction (fun z => l ⟨nz,z⟩)
    constructor
    · rintro (⟨z,_⟩|⟨j,s,g⟩|⟨l',_⟩)
      · exact (nz z).elim
      · refine ⟨⟨fun p hp => let ⟨x,y,xw,_,e⟩ := g.1 p hp
          ⟨x,y,xw,trivial,e⟩,g.2⟩,fun k y ky => ?_⟩
        change IU4102.row C (childRank L i k) y
        rw [childRank_succ HZ (L:=L) s k]
        exact (IU4103.typed g ky).2
      · exact (l l').elim
    · rintro ⟨g,h⟩
      obtain ⟨j,s⟩ := ex
      refine .inr (.inl ⟨j,s,⟨?_,g.2⟩⟩)
      intro p pp
      obtain ⟨k,y,kw,_,kyp⟩ := g.1 p pp
      let n : N M := ⟨k,kw⟩
      exact ⟨k,y,kw,childRank_succ HZ (L:=L) s n ▸ h n y ⟨p,pp,kyp⟩,kyp⟩



private theorem slot_bits (x : M.obj) : Inside (val M x) :=
  graph_exists ((FnV.rd (V.const x)).call (Num.norm (V.root M)))

def zeroEncode (x : M.obj) := tape (val M x)

private theorem zeroGraph (x : Real M) :
    IU4102.graph (graphOf (bit x)) (IU4102.el M.omega) IU4102.Native.Bits := by
  have g := (bitIn x).graph
  have q := (numeric_play_iff (graphOf (bit x))).mpr (g.fun_eq.symm ▸ g)
  refine ⟨?_,q.2⟩
  intro p hp
  obtain ⟨i,rfl⟩ := (g p).mp hp
  refine ⟨i.v,(bit x i).v,i.ok,?_,(pair_iff _ _ _).mpr rfl⟩
  unfold bit
  split
  · exact .inr ⟨M.empty,M.empty_spec,fun z => IU633FO.succMem (i:=(0 : N M)) (x:=z)⟩
  · exact .inl M.empty_spec

private theorem zero_bits_value (HZ : IU4102.ZF M.obj) {v : M.obj} (hv : IU4102.Native.Bits v) :
    v = M.empty ∨ v = (1 : N M).v := by
  rcases hv with v0|⟨z,z0,s⟩
  · exact .inl (IU4103.emptyEq HZ v0 M.empty_spec)
  · have e := IU4103.emptyEq HZ z0 M.empty_spec
    subst z
    exact .inr (M.ext _ _ fun k => (s k).trans
      (IU633FO.succMem (i:=(0 : N M)) (x:=k)).symm)

private theorem zero_recover (HZ : IU4102.ZF M.obj) {x : M.obj}
    (hx : IU4102.graph x (IU4102.el M.omega) IU4102.Native.Bits) :
    graphOf (bit (zeroEncode x)) = x := by
  have hr := zeroGraph (zeroEncode x)
  have hg := (bitIn (zeroEncode x)).graph
  apply old_graph_eq_read HZ hr hx
  intro i hi
  let n : N M := ⟨i,hi⟩
  have a := legal_read_old hx hi
  have b := zero_bits_value HZ (IU4103.typed hx a).2
  have e : bit (zeroEncode x) n = val M x n := by
    unfold zeroEncode
    rw [(slot_bits x).bit_tape]
    unfold val
    rcases b with b|b
    · rw [b,show asN M M.empty = (0 : N M) from asN_v 0]
      simp [IU823FO.bool]
    · rw [b,asN_v]; simp [IU823FO.bool,nz]
  have re : IU4102.val (graphOf (bit (zeroEncode x))) n.v (bit (zeroEncode x) n).v :=
    (val_iff _ _ _).mpr ((hg _).mpr ⟨n,rfl⟩)
  have en : (asN M (read M x i)).v = read M x i := by
    rcases b with b|b
    · rw [b,show asN M M.empty = (0 : N M) from asN_v 0]; rfl
    · rw [b,asN_v]
  exact (read_old hr re).trans ((congrArg N.v e).trans en)

private theorem zero_onto (x : Real M) : zeroEncode (graphOf (bit x)) = x := by
  apply Real.by_bit
  intro i
  unfold zeroEncode
  rw [(slot_bits _).bit_tape,(bitIn x).graph.fun_eq,bit_bool]

theorem zero_cantor (HZ : IU4102.ZF M.obj) {Y : M.obj}
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) IU4102.Native.Bits) :
    CantorMap (IU4102.el Y) (graphSet Y (fun x => (zeroEncode x).v)) := by
  obtain ⟨g,e⟩ := built_graph Y (P:=IU4102.el (cantor M))
    ((FnV.rd (V.root M)).tape.v) (fun x _ => (M.power_spec _ _).mpr (zeroEncode x).sub)
  refine ⟨g,?_,?_⟩
  · intro x y z xz yz
    obtain ⟨hx,ax⟩ := (e x z).mp xz
    obtain ⟨hy',ay⟩ := (e y z).mp yz
    have ex : zeroEncode x = zeroEncode y := Real.ext (ax.symm.trans ay)
    exact (zero_recover HZ ((hy _).mp hx)).symm.trans
      ((congrArg (fun b : Real M => graphOf (bit b)) ex).trans (zero_recover HZ ((hy _).mp hy')))
  · intro z hz
    let x : Real M := ⟨z,(M.power_spec _ _).mp hz⟩
    exact ⟨graphOf (bit x),(e _ _).mpr ⟨(hy _).mpr (zeroGraph x),(congrArg Real.v (zero_onto x)).symm⟩⟩

def stage (L C i R : M.obj) :=
  graphSet (read M C i) (fun x =>
    if IU4102.void i then (zeroEncode x).v else (encodedProduct (childMaps L i R) x).v)

theorem stage_code {L C i R : Γ → M.obj} (dL : V A L) (dC : V A C) (di : V A i) (dR : V A R) :
    V A (fun t => stage (L t) (C t) (i t) (R t)) :=
  graphSet_code (dC.rd di)
    (v_cond (IU4101RawCoordinates.zero_code di.up) ((FnV.rd (V.last A)).tape.v)
      (encoded_product_code (childMaps_code dL.up di.up dR.up) (V.last A)).v)

private theorem cantormap_domain {P Q : M.obj → Prop} {f : M.obj} (g : CantorMap P f)
    (e : ∀ x, P x ↔ Q x) : CantorMap Q f := by
  have eq : P = Q := funext fun x => propext (e x)
  exact eq ▸ g

theorem row_read {a L C E Q i : M.obj} (tw : IU4102.tower M.omega a L C E Q)
    (il : IU4102.le i a) (x : M.obj) : M.mem x (read M C i) ↔ IU4102.row C i x := by
  have v := legal_read_old tw.1 il
  refine ⟨fun h => ⟨_,v,h⟩,?_⟩
  rintro ⟨r,cr,h⟩
  exact (IU4103.unique tw.1 cr v) ▸ h

theorem stage_good (HZ : IU4102.ZF M.obj) {a L C E Q i R : M.obj}
    (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (il : IU4102.le i a)
    (ls : IU4102.lim i → ∀ k, LadderDomain L i k ↔ M.mem k M.omega)
    (history : ∀ j, M.mem j i → CantorMap (IU4102.row C j) (read M R j)) :
    CantorMap (IU4102.row C i) (stage L C i R) := by
  by_cases z : IU4102.void i
  · have eq := IU4103.emptyEq HZ z M.empty_spec
    subst i
    unfold stage
    simp only [ite_eq_left z]
    exact cantormap_domain (zero_cantor HZ (fun x => (row_read tw il x).trans (zeroRow M tw il x)))
      (row_read tw il)
  · have e (x : M.obj) : M.mem x (read M C i) ↔ Roster (fun k => IU4102.row C (childRank L i k)) x :=
      (row_read tw il x).trans (nonzero_row HZ tw lad il z ls x)
    have h (k : N M) : CantorMap (IU4102.row C (childRank L i k)) (read M (childMaps L i R) k.v) := by
      rw [childMaps_read]
      apply history
      by_cases l : IU4102.lim i
      · exact (childRank_limit lad l (ls l) k).2
      · obtain ⟨j,s⟩ : ∃ j, IU4102.succ j i := Classical.byContradiction (fun n => l ⟨z,n⟩)
        rw [childRank_succ HZ s k]
        exact (s j).mpr (.inr rfl)
    unfold stage
    simp only [ite_eq_right z]
    exact cantormap_domain (cantor_product HZ e h) (row_read tw il)



private theorem val_code {f x y : Γ → M.obj} (df : V A f) (dx : V A x) (dy : V A y) :
    D A (fun t => IU4102.val (f t) (x t) (y t)) :=
  ((dx.ord dy).mem df).congr (fun _ => (val_iff _ _ _).symm)

theorem cantorMap_code {Y F : Γ → M.obj} (dY : V A Y) (dF : V A F) :
    D A (fun t => CantorMap (IU4102.el (Y t)) (F t)) := by
  have g : D A (fun t => IU4102.graph (F t) (IU4102.el (Y t)) (IU4102.el (cantor M))) := by
    let s := fun n => match n with | 0 => F | 1 => Y | _+2 => fun _ => cantor M
    have ds (n : Nat) : V A (s n) := by rcases n with _|_|n <;> first | exact dF | exact dY | exact V.const _
    exact (IU4101RawCoordinates.of_formula (IU4103.mapsF 0 1 2) ds).congr
      (fun t => IU4103.mapsS (fun n => s n t) 0 1 2)
  have i : D A (fun t => ∀ x y z, IU4102.val (F t) x z → IU4102.val (F t) y z → x = y) := by
    apply D.all
    apply D.all
    apply D.all
    let x := (V.last A).up.up
    let y := (V.last A.up).up
    let z := V.last A.up.up
    exact (val_code dF.up.up.up x z).imp ((val_code dF.up.up.up y z).imp (x.eq y))
  have o : D A (fun t => ∀ z, M.mem z (cantor M) → ∃ x, IU4102.val (F t) x z) := by
    apply D.all
    apply D.imp ((V.last A).mem (V.const _))
    apply D.ex
    exact val_code dF.up.up (V.last A.up) (V.last A).up
  exact (g.and (i.and o)).congr fun _ => ⟨fun ⟨g,i,o⟩ => ⟨g,i,o⟩,fun h => ⟨h.graph,h.inj,h.onto⟩⟩

theorem past_read {F r i j : M.obj} {P Q : M.obj → Prop}
    (g : IU4102.graph F P Q) (p : IU4103.past F i r) (ji : M.mem j i) (jP : P j) :
    read M r j = read M F j := by
  have eq (y : M.obj) : IU4102.val r j y ↔ IU4102.val F j y := by
    constructor
    · rintro ⟨q,qm,e⟩
      exact ⟨q,((p q).mp qm).1,e⟩
    · rintro ⟨q,qm,e⟩
      exact ⟨q,(p q).mpr ⟨qm,j,ji,y,e⟩,e⟩
  exact pick_spec ((val_iff _ _ _).mp ((eq _).mpr (legal_read_old g jP)))
    (fun y u => IU4103.unique g ((eq _).mp ((val_iff _ _ _).mpr u)) (legal_read_old g jP))

/-- One actual model-internal transfinite chart dictionary for all
    rows below the height, produced by the original pure-membership
    functional recursion. Correctness uses internal Foundation, and
    the typed successor/limit product at its real predecessor rows. -/
theorem all_target_maps (HZ : IU4102.ZF M.obj) {a L C E Q : M.obj}
    (oa : IU4102.ord a) (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (slot : ∀ i, M.mem i a → IU4102.lim i → ∀ k, LadderDomain L i k ↔ M.mem k M.omega) :
    ∃ F, IU4102.fam F (IU4102.el a) ∧
      ∀ i, M.mem i a → CantorMap (IU4102.row C i) (read M F i) := by
  let A := (base M).up.up
  let i := (V.root M).up.up
  let R := (V.last (base M)).up
  let y := V.last (base M).up
  have d : D A (fun t => t.2 = stage L C t.1.1 t.1.2) :=
    y.eq (stage_code (V.const L) (V.const C) i R)
  obtain ⟨p,s,e⟩ := compile_stage d
  have tot : RecTotal p s a := fun i R _ _ => ⟨stage L C i R,e i R⟩
  obtain ⟨F,rf⟩ := internalFunctionalRecursion HZ oa tot a (.inr rfl)
  have zero : D (base M) (fun i => ¬ CantorMap (IU4102.el (read M C i)) (read M F i)) :=
    (cantorMap_code ((V.const C).rd (V.root M)) ((V.const F).rd (V.root M))).neg
  obtain ⟨Bad,bad⟩ := sep a zero
  refine ⟨F,rf.1,fun i ia => ?_⟩
  suffices h : ∀ i, M.mem i a → CantorMap (IU4102.el (read M C i)) (read M F i) from
    cantormap_domain (h i ia) (row_read tw (.inl ia))
  intro j ja
  apply Classical.byContradiction
  intro k
  have jBad := (bad j).mpr ⟨ja,k⟩
  obtain ⟨i,hi,min⟩ := M.foundation Bad (fun eq => M.empty_spec j (eq ▸ jBad))
  have ⟨ia,ib⟩ := (bad i).mp hi
  have v := legal_read_old rf.1 ia
  obtain ⟨r,pr,er⟩ := rf.2 i (read M F i) ia v
  have e' : read M F i = stage L C i r := (e i r _).mp er
  have ih (j : M.obj) (ji : M.mem j i) : CantorMap (IU4102.row C j) (read M r j) := by
    have ja : M.mem j a := oa.1 i ia j ji
    have h : CantorMap (IU4102.el (read M C j)) (read M F j) := Classical.byContradiction
      (fun jn => min j ji ((bad j).mpr ⟨ja,jn⟩))
    rw [past_read rf.1 pr ji ja]
    exact cantormap_domain h (row_read tw (.inl ja))
  apply ib
  rw [e']
  exact cantormap_domain (stage_good HZ tw lad (.inl ia) (slot i ia) ih) (fun x => (row_read tw (.inl ia) x).symm)

/-- Actual Cantor target chart and exact leaf-cylinder basis at every
    designated row below the original height, under the actual
    omega-domain ladders, with no supplied chart family. -/
theorem all_target_charts (HZ : IU4102.ZF M.obj) {a L C E Q : M.obj}
    (oa : IU4102.ord a) (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (slot : ∀ i, M.mem i a → IU4102.lim i → ∀ k, LadderDomain L i k ↔ M.mem k M.omega)
    (i : M.obj) (ia : M.mem i a) :
    ∃ Y T f, (∀ y, M.mem y Y ↔ IU4102.row C i y) ∧
      IU4101.Basic M.omega Y T ∧ Chart Y T (cantor M) f := by
  obtain ⟨F,_,hF⟩ := all_target_maps HZ oa tw lad slot
  let Y := read M C i
  let f := read M F i
  have g : CantorMap (IU4102.el Y) f :=
    cantormap_domain (hF i ia) (fun x => (row_read tw (.inl ia) x).symm)
  obtain ⟨T,hT,t,_⟩ := charted_basis g.graph (fun _ u => u) g.onto g.inj
  exact ⟨Y,T,f,row_read tw (.inl ia),hT,t⟩



/-- All local selector clauses of the original §4.10.1 on one actual
    signed source basis. Every designated code row below the original
    height gets its actual target chart and continuous selection for
    arbitrary internal FullRelation. Neither RangeInto nor global
    simultaneous canonization is taken as a premise or a conclusion. -/
theorem all_local_selects (M : Model.{u}) (HZ : IU4102.ZF M.obj)
    (hw : IU4102.omega M.omega) (ad : IU4102.AD M.omega)
    {a X L C E Q : M.obj} (oa : IU4102.ord a) (na : ¬ IU4102.void a)
    (cnt : IU4102.emb (IU4102.el a) (IU4102.el M.omega))
    (raw : ∀ D, M.mem D X ↔ IU4102.Native.RawAddressData M.omega a D)
    (tw : IU4102.tower M.omega a L C E Q) (lad : IU4102.ladder M.omega a L)
    (slot : ∀ i, M.mem i a → IU4102.lim i → ∀ k, LadderDomain L i k ↔ M.mem k M.omega) :
    ∃ B, IU4101.Basic M.omega X B ∧ ∀ c, M.mem c a →
      ∃ Y T, (∀ y, M.mem y Y ↔ IU4102.row C c y) ∧ IU4101.Basic M.omega Y T ∧
        ∀ R, IU4101.FullRelation X C c R → IU4101.Selects M.omega X B C c T R := by
  obtain ⟨P,C',B,G,f,_,xp,r,src,dense⟩ :=
    IU4101PhysicalTopology.chart_of_physical_carrier M HZ hw ad oa na cnt raw
  have ba : IU4101.Basic M.omega X B := xp ▸ r.basic
  refine ⟨B,ba,fun c ca => ?_⟩
  obtain ⟨Y,T,k,yr,bt,dst⟩ := all_target_charts HZ oa tw lad slot c ca
  exact ⟨Y,T,yr,bt,fun R h => selects_of_charts ad ba src dense dst yr h⟩


end IU4101ProductRows
