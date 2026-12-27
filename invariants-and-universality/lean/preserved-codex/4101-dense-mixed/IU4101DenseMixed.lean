import IU4101ChartLift
import IU823Codes

open IU16410 IU823FO IU4101ChartLift IU4101ADRecoding InvariantsUniversality.Chapter6.InternalJ Classical
open IU823FO.Machine
noncomputable section
namespace IU4101DenseMixed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem pairing_onto (n : N M) : ∃ i j, cp i j = n := by
  apply D.ind (r:=fun n => ∃ i j, cp i j = n) _ _ _ n
  · apply D.exN
    apply D.exN
    let i := Num.norm (V.last (base M)).up
    let j := Num.norm (V.last (base M).up)
    exact (i.cp j).eq (Num.norm (V.root M)).up.up
  · exact ⟨0,0,by simp [cp]⟩
  · rintro _ ⟨i,j,rfl⟩
    obtain rfl | ⟨k,rfl⟩ := casesN i
    · refine ⟨S j,0,?_⟩
      simp [cp,ts]
    · refine ⟨k,S j,?_⟩
      simp [cp,sp]

theorem pair_split (n : N M) : cp (lo n) (hi n) = n := by
  obtain ⟨i,j,rfl⟩ := pairing_onto n
  rw [lo_cp,hi_cp]

private theorem cut_plus (a b : N M) : cut (plus a b) a = b := by
  apply D.ind (r:=fun a => cut (plus a b) a = b) _ _ _ a
  · let i := Num.norm (V.root M)
    exact ((i.add (Num.const b)).cut i).eq (Num.const b)
  · simp
  · intro i h
    rwa [sp,cutss]

private theorem plus_cut (a b : N M) (h : a ≤ b) : plus a (cut b a) = b := by
  apply D.ind (r:=fun a => ∀ b : N M, a ≤ b → plus a (cut b a) = b) _ _ _ a b h
  · apply D.allN
    let i := Num.norm (V.root M).up
    let j := Num.norm (V.last (base M))
    exact (Num.le i j).imp ((i.add (j.cut i)).eq j)
  · intro i _
    simp
  · intro i k j hj
    obtain rfl | ⟨u,rfl⟩ := casesN j
    · exact (lt0 _ (Sle.mp hj)).elim
    · rw [cutss,sp,k u (ltS.mp (Sle.mp hj))]

def mark (x : Real M) (i j : N M) := bit x (cp i j) = 1
def Valid (x : Real M) := ∀ i : N M, ∃ j : N M, mark x i j
def numeral (x : Real M) (i : N M) := pick 0 (Smallest (mark x i))

theorem mark_code {x : Γ → Real M} (dx : RV A x) {i j : Γ → N M}
    (di : Num A i) (dj : Num A j) : D A (fun t => mark (x t) (i t) (j t)) :=
  (dx.bit.call (di.cp dj)).eq (Num.const 1)

theorem valid_code {x : Γ → Real M} (dx : RV A x) : D A (fun t => Valid (x t)) := by
  apply D.allN
  apply D.exN
  exact mark_code dx.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up))

theorem numeral_code {x : Γ → Real M} (dx : RV A x) {i : Γ → N M} (di : Num A i) :
    Num A (fun t => numeral (x t) (i t)) := by
  unfold numeral Smallest
  apply Num.pick
  let j := Num.norm (V.last A)
  exact (mark_code dx.up di.up j).and (D.allN
    (((Num.norm (V.last A.up)).lt j.up).imp
     (mark_code dx.up.up di.up.up (Num.norm (V.last A.up))).neg))

theorem numeral_inside (x : Real M) : Inside (numeral x) :=
  graph_exists (numeral_code (RV.const x) (Num.norm (V.root M)))

theorem numeral_spec {x : Real M} (h : Valid x) (i : N M) :
    Smallest (mark x i) (numeral x i) := by
  obtain ⟨j,hj⟩ := least (mark_code (RV.const x) (Num.const i) (Num.norm (V.root M))) (h i)
  have e : numeral x i = j := pick_spec hj (fun _ k => k.eq hj)
  rwa [e]

private def packed (p : Fn M) (b : Real M) (i j : N M) :=
  if j < p i then 0 else if j = p i then 1 else bit b (cp i (cut (pred j) (p i)))

/-- Each independent Cantor lane contains a unary marker for the
    numerical coordinate, followed by its free binary payload. -/
def pack (p : Fn M) (b : Real M) := tape (fun k => packed p b (lo k) (hi k))

theorem pack_code {p : Γ → Fn M} (dp : FnV A p) {b : Γ → Real M} (db : RV A b) :
    RV A (fun t => pack (p t) (b t)) := by
  apply FnV.tape
  let k := Num.norm (V.last A)
  let n := dp.up.call k.lo
  exact Num.cond (k.hi.lt n) (Num.const 0) (Num.cond (k.hi.eq n) (Num.const 1)
    (db.up.bit.call (k.lo.cp (k.hi.pred.cut n))))

private theorem packed_inside {p : Fn M} (hp : Inside p) (b : Real M) :
    Inside (fun k => packed p b (lo k) (hi k)) := by
  let k := Num.norm (V.root M)
  let n := (FnV.fixed hp).call k.lo
  exact graph_exists (Num.cond (k.hi.lt n) (Num.const 0) (Num.cond (k.hi.eq n) (Num.const 1)
    ((RV.const b).bit.call (k.lo.cp (k.hi.pred.cut n)))))

theorem pack_bit {p : Fn M} (hp : Inside p) (b : Real M) (i j : N M) :
    bit (pack p b) (cp i j) = packed p b i j := by
  unfold pack
  rw [(packed_inside hp b).bit_tape,lo_cp,hi_cp]
  unfold packed
  split
  · simp [IU823FO.bool]
  · split
    · simp [IU823FO.bool,nz]
    · exact bit_bool _ _

theorem pack_valid {p : Fn M} (hp : Inside p) (b : Real M) : Valid (pack p b) := by
  intro i
  exact ⟨p i,by simp [mark,pack_bit hp,packed,ir]⟩

theorem numeral_pack {p : Fn M} (hp : Inside p) (b : Real M) :
    numeral (pack p b) = p := by
  funext i
  apply (numeral_spec (pack_valid hp b) i).eq
  refine ⟨by simp [mark,pack_bit hp,packed,ir],fun j h => ?_⟩
  have e : (0 : N M) ≠ 1 := (sn (0 : N M)).symm
  simp [mark,pack_bit hp,packed,h,e]

private def tailValue (x : Real M) (i j : N M) :=
  bit x (cp i (S (plus (numeral x i) j)))

/-- Decode the whole unconstrained binary payload after the marker in
    every column. The natural decoder is unique internal least search. -/
def tails (x : Real M) := tape (fun k => tailValue x (lo k) (hi k))

theorem tails_code {x : Γ → Real M} (dx : RV A x) : RV A (fun t => tails (x t)) := by
  apply FnV.tape
  let k := Num.norm (V.last A)
  exact dx.up.bit.call (k.lo.cp (((numeral_code dx.up k.lo).add k.hi).s))

private theorem tail_inside (x : Real M) :
    Inside (fun k => tailValue x (lo k) (hi k)) := by
  let k := Num.norm (V.root M)
  exact graph_exists ((RV.const x).bit.call (k.lo.cp (((numeral_code (RV.const x) k.lo).add k.hi).s)))

theorem tails_bit (x : Real M) (i j : N M) :
    bit (tails x) (cp i j) = tailValue x i j := by
  unfold tails
  rw [(tail_inside x).bit_tape,lo_cp,hi_cp]
  exact bit_bool _ _

theorem tails_pack {p : Fn M} (hp : Inside p) (b : Real M) :
    tails (pack p b) = b := by
  apply Real.by_bit
  intro k
  obtain ⟨i,j,rfl⟩ := pairing_onto k
  rw [tails_bit]
  have h : p i < S (plus (p i) j) := ltS.mpr (leP _ _)
  unfold tailValue
  rw [numeral_pack hp]
  rw [pack_bit hp]
  simp [packed,nlt (le_of_lt h),Ne.symm (ne_of_lt h),pred_s,cut_plus]

theorem pack_unpack {x : Real M} (h : Valid x) :
    pack (numeral x) (tails x) = x := by
  apply Real.by_bit
  intro k
  obtain ⟨i,j,rfl⟩ := pairing_onto k
  rw [pack_bit (numeral_inside x)]
  unfold packed
  by_cases l : j < numeral x i
  · have e := (numeral_spec h i).2 j l
    simp [l]
    unfold mark at e
    unfold bit
    split <;> first | exact rfl | exact (e (by simp_all [bit])).elim
  · by_cases e : j = numeral x i
    · subst j
      simpa [l,mark] using (numeral_spec h i).1.symm
    · have t : numeral x i < j := by
        rcases total j (numeral x i) with ⟨f|f⟩|g
        · exact (e f).elim
        · exact (l f).elim
        · exact g
      obtain rfl|⟨u,rfl⟩ := casesN j
      · exact (lt0 _ t).elim
      · simp only [l,e,ite_false,pred_s]
        rw [tails_bit]
        unfold tailValue
        rw [plus_cut (numeral x i) u (ltS.mp t)]


private theorem cp_mon {i a b : N M} (h : a ≤ b) : cp i a ≤ cp i b :=
  h.elim (fun e => Or.inl (congrArg (cp i) e)) (fun e => le_of_lt (cp_lt (strictR i e)))

private theorem pred_le (a : N M) : pred a ≤ a := by
  obtain rfl|⟨b,rfl⟩ := casesN a
  · rw [pred0]
    exact zle _
  · rw [pred_s]; exact le_of_lt (next _)

private theorem cut_bound (a b : N M) : cut a b ≤ a := by
  apply D.ind (r:=fun b => cut a b ≤ a) _ _ _ b
  · let i := Num.norm (V.root M)
    exact ((Num.const a).cut i).le (Num.const a)
  · simp [IU823FO.refl]
  · intro i h
    rw [cuts]
    exact ll (pred_le _) h

def MovesAgree (p q : Fn M) (n : N M) := ∀ i : N M, i < n → p i = q i

/-- A single actual prefix of the two streams controls each bounded
    observation of the packed Cantor real. -/
theorem pack_agree {p q : Fn M} (hp : Inside p) (hq : Inside q)
    {b b' : Real M} {n : N M} (e : MovesAgree p q n) (f : IU4101Cantor.Agree b b' n) :
    IU4101Cantor.Agree (pack p b) (pack q b') n := by
  intro k hk
  obtain ⟨i,j,rfl⟩ := pairing_onto k
  rw [pack_bit hp,pack_bit hq]
  unfold packed
  rw [e i (llt (cpL _ _) hk)]
  have r : cp i (cut (pred j) (q i)) ≤ cp i j :=
    cp_mon (ll (cut_bound _ _) (pred_le _))
  rw [f _ (llt r hk)]

private theorem first_agree {x y : Real M} {i n : N M} (hx : Valid x)
    (h : cp i (numeral x i) < n) (a : IU4101Cantor.Agree x y n) :
    numeral x i = numeral y i := by
  have old := numeral_spec hx i
  have ny : Smallest (mark y i) (numeral x i) := by
    refine ⟨by unfold mark at *; rw [←a _ h]; exact old.1,fun j hj e => ?_⟩
    have l : cp i j < n := IU823FO.trans (cp_lt (strictR i hj)) h
    exact old.2 j hj ((a _ l).trans e)
  exact (pick_spec ny (fun _ t => t.eq ny)).symm

private theorem payload_agree {x y : Real M} {i j n : N M} (hx : Valid x)
    (h : cp i (S (plus (numeral x i) j)) < n) (a : IU4101Cantor.Agree x y n) :
    bit (tails x) (cp i j) = bit (tails y) (cp i j) := by
  rw [tails_bit,tails_bit]
  unfold tailValue
  have l : numeral x i < S (plus (numeral x i) j) := ltS.mpr (leP _ _)
  have c : cp i (numeral x i) < n := IU823FO.trans (cp_lt (strictR i l)) h
  rw [←first_agree hx c a]
  exact a _ h

/-- Finite bounding uses the model's own induction, not an external
    argument that its internal finite objects are standard. -/
theorem prefix_bounded {f : Fn M} (df : Inside f) (n : N M) :
    ∃ m : N M, ∀ j : N M, j < n → f j < m := by
  apply D.ind (r:=fun n => ∃ m : N M, ∀ j : N M, j < n → f j < m) _ _ _ n
  · apply D.exN
    apply D.allN
    let n := Num.norm (V.root M).up.up
    let m := Num.norm (V.last (base M)).up
    let j := Num.norm (V.last (base M).up)
    exact (j.lt n).imp (((FnV.fixed df).call j).lt m)
  · exact ⟨0,fun j h => (lt0 j h).elim⟩
  · rintro i ⟨m,h⟩
    refine ⟨plus m (S (f i)),fun j u => ?_⟩
    rcases ltS.mp u with rfl|v
    · exact tll (next _) (leQ _ _)
    · exact tll (h j v) (leP _ _)

/-- A single actual Cantor prefix controls any specified internally
    finite list of decoded numeral and binary payload coordinates. -/
theorem unpack_agree {x : Real M} (hx : Valid x) (n : N M) :
    ∃ m : N M, ∀ y : Real M, IU4101Cantor.Agree x y m →
      MovesAgree (numeral x) (numeral y) n ∧ IU4101Cantor.Agree (tails x) (tails y) n := by
  let f : Fn M := fun k =>
    plus (cp k (numeral x k)) (cp (lo k) (S (plus (numeral x (lo k)) (hi k))))
  let i := Num.norm (V.root M)
  have df : Inside f := graph_exists
    ((i.cp (numeral_code (RV.const x) i)).add
      (i.lo.cp (((numeral_code (RV.const x) i.lo).add i.hi).s)))
  obtain ⟨m,h⟩ := prefix_bounded df n
  refine ⟨m,fun y a => ⟨fun j hj => first_agree hx (llt (leP _ _) (h j hj)) a,?_⟩⟩
  intro j hj
  have c : cp (lo j) (S (plus (numeral x (lo j)) (hi j))) < m :=
    llt (leQ _ _) (h j hj)
  have e := payload_agree (j:=hi j) hx c a
  rwa [pair_split] at e

/-- The simultaneous marker condition is an actual internal Cantor
    subset, dense, indeed with a literal dense-open graph presentation. -/
theorem valid_dense (w : N M) :
    ∃ x : Real M, Fits x w ∧ Valid x := by
  let f : Fn M := fun i => if i < lo w then look w i else 1
  let i := Num.norm (V.root M)
  have df : Inside f := graph_exists
    (Num.cond (i.lt (Num.const _)) ((Num.const w).look i) (Num.const _))
  refine ⟨tape f,fun i hi => ?_,fun i => ⟨lo w,?_⟩⟩
  · simp [df.bit_tape,f,hi]
  · have h : ¬ cp i (lo w) < lo w := nlt (cpR _ _)
    simp [mark,df.bit_tape,f,h,IU823FO.bool,nz]

theorem actual_image (M : Model.{u}) :
    ∃ G : M.obj, M.sub G (cantor M) ∧ DenseChart G ∧
      ∀ x : Real M, M.mem x.v G ↔ Valid x := by
  obtain ⟨G,e⟩ := sep (cantor M) (valid_code (RV.view (V.root M)))
  have q (x : Real M) : M.mem x.v G ↔ Valid x := by
    rw [e,view_eq]
    exact and_iff_right ((M.power_spec _ _).mpr x.sub)
  exact ⟨G,fun x hx => ((e x).mp hx).1,
    fun w => let ⟨x,a,b⟩ := valid_dense w; ⟨x,a,(q x).mpr b⟩,q⟩



private def firstObj (z : M.obj) :=
  pick M.empty (fun p => ∃ b, z = M.ordered p b)
private def secondObj (z : M.obj) :=
  pick M.empty (fun b => ∃ p, z = M.ordered p b)

private theorem first_of_pair (p b : M.obj) : firstObj (M.ordered p b) = p :=
  pick_spec ⟨b,rfl⟩ (fun _ ⟨_,e⟩ => (op_inj e).1.symm)
private theorem second_of_pair (p b : M.obj) : secondObj (M.ordered p b) = b :=
  pick_spec ⟨p,rfl⟩ (fun _ ⟨_,e⟩ => (op_inj e).2.symm)

private theorem first_code {z : Γ → M.obj} (dz : V A z) : V A (fun t => firstObj (z t)) := by
  apply V.pick (r:=fun t p => ∃ b, z t = M.ordered p b) (V.const M.empty)
  apply D.ex
  exact dz.up.up.eq ((V.last A).up.ord (V.last A.up))

private theorem second_code {z : Γ → M.obj} (dz : V A z) : V A (fun t => secondObj (z t)) := by
  apply V.pick (r:=fun t b => ∃ p, z t = M.ordered p b) (V.const M.empty)
  apply D.ex
  exact dz.up.up.eq ((V.last A.up).ord (V.last A).up)

/-- Actual model objects pairing a natural-valued graph and a binary real. -/
def Mixed (M : Model.{u}) (z : M.obj) :=
  ∃ f b, z = M.ordered f b ∧ Graph (val M f) f ∧ M.mem b (cantor M)

private theorem mixed_code (M : Model.{u}) : D (base M) (Mixed M) := by
  unfold Mixed
  apply D.ex
  apply D.ex
  let f := (V.last (base M)).up
  let b := V.last ((base M).up)
  exact ((V.root M).up.up.eq (f.ord b)).and
    ((D.graph (FnV.rd f) f).and (b.mem (V.const (cantor M))))

theorem actual_mixed (M : Model.{u}) :
    ∃ X : M.obj, ∀ z, M.mem z X ↔ Mixed M z := by
  let B := M.power (M.power (M.power M.omega))
  let U := M.sUnion (M.pair B (cantor M))
  obtain ⟨X,h⟩ := sep (M.power (M.power U)) (mixed_code M)
  refine ⟨X,fun z => (h z).trans ⟨And.right,fun m => ⟨?_,m⟩⟩⟩
  obtain ⟨f,b,rfl,hf,hb⟩ := m
  have hU₁ : M.mem f U := (M.union_spec _ _).mpr ⟨B,(M.pair_spec _ _ _).mpr (.inl rfl),graph_bound hf⟩
  have hU₂ : M.mem b U := (M.union_spec _ _).mpr ⟨cantor M,(M.pair_spec _ _ _).mpr (.inr rfl),hb⟩
  apply (M.power_spec _ _).mpr
  intro s hs
  apply (M.power_spec _ _).mpr
  intro t ht
  rcases (M.pair_spec _ _ _).mp hs with rfl|rfl
  · rcases (M.pair_spec _ _ _).mp ht with rfl|rfl <;> exact hU₁
  · rcases (M.pair_spec _ _ _).mp ht with rfl|rfl
    · exact hU₁
    · exact hU₂

private def naturalPart (z : M.obj) := val M (firstObj z)
private def binaryPart (z : M.obj) := view M (secondObj z)
private def mixedPack (z : M.obj) := pack (naturalPart z) (binaryPart z)

private theorem parts {z : M.obj} (hz : Mixed M z) :
    z = M.ordered (firstObj z) (binaryPart z).v ∧ Graph (naturalPart z) (firstObj z) := by
  obtain ⟨f,b,rfl,hf,hb⟩ := hz
  unfold naturalPart binaryPart
  rw [first_of_pair,second_of_pair]
  let b' : Real M := ⟨b,(M.power_spec _ _).mp hb⟩
  have vb := view_eq b'
  change view M b = b' at vb
  rw [vb]
  exact ⟨rfl,hf⟩

private theorem originalParts {p : Fn M} (hp : Inside p) (b : Real M) :
    naturalPart (M.ordered (graphOf p) b.v) = p ∧
      binaryPart (M.ordered (graphOf p) b.v) = b := by
  unfold naturalPart binaryPart
  rw [first_of_pair,second_of_pair,hp.graph.fun_eq,view_eq]
  exact ⟨rfl,rfl⟩

def Matches (z : M.obj) (w : N M) :=
  (∀ i : N M, i < lo (lo w) → naturalPart z i = look (lo w) i) ∧
    Fits (binaryPart z) (hi w)

theorem matches_code {z : Γ → M.obj} (dz : V A z) {w : Γ → N M} (dw : Num A w) :
    D A (fun t => Matches (z t) (w t)) := by
  apply D.and
  · apply D.allN
    let i := Num.norm (V.last A)
    exact (i.lt dw.up.lo.lo).imp
      (((FnV.rd (first_code dz)).up.call i).eq (dw.up.lo.look i))
  · exact IU4101Cantor.fits_def (RV.view (second_code dz)) dw.hi

private def neighborhood (X : M.obj) (w : N M) :=
  pick M.empty (fun U => ∀ z, M.mem z U ↔ M.mem z X ∧ Matches z w)

private theorem neighborhood_spec (X : M.obj) (w : N M) (z : M.obj) :
    M.mem z (neighborhood X w) ↔ M.mem z X ∧ Matches z w := by
  obtain ⟨S,h⟩ := sep X (matches_code (V.root M) (Num.const w))
  have e : neighborhood X w = S := pick_spec h (fun U hU => M.ext _ _ fun z => (hU z).trans (h z).symm)
  rw [e,h]

private theorem neighborhood_code (X : M.obj) {w : Γ → N M} (dw : Num A w) :
    V A (fun t => neighborhood X (w t)) := by
  apply V.pick (r:=fun t U => ∀ z, M.mem z U ↔ M.mem z X ∧ Matches z (w t)) (V.const M.empty)
  apply D.all
  let z := V.last A.up
  exact (z.mem (V.last A).up).iff ((z.mem (V.const X)).and (matches_code z dw.up.up))

def prefixWords (z : M.obj) (n : N M) :=
  cp (tab n (naturalPart z)) (tab n (bit (binaryPart z)))

theorem prefix_matches {z : M.obj} (hz : Mixed M z) (n : N M) :
    Matches z (prefixWords z n) := by
  unfold Matches prefixWords
  rw [lo_cp,hi_cp]
  refine ⟨fun i h => (look_tab ⟨_,(parts hz).2⟩ (by simpa using h)).symm,?_⟩
  intro i h
  rw [look_tab (bitIn _) (show i < n by simpa only [lo_tab] using h),bit_bool]

theorem prefix_read (x y : M.obj) (n : N M) (hx : Mixed M x)
    (hy : Matches y (prefixWords x n)) :
    MovesAgree (naturalPart x) (naturalPart y) n ∧
      IU4101Cantor.Agree (binaryPart x) (binaryPart y) n := by
  have px := prefix_matches hx n
  unfold Matches prefixWords at px hy
  rw [lo_cp,hi_cp,lo_tab] at px hy
  refine ⟨fun i hi => (px.1 i hi).trans (hy.1 i hi).symm,fun i hi => ?_⟩
  have h : i < lo (tab n (bit (binaryPart x))) := by rw [lo_tab]; exact hi
  exact (px.2 i h).trans (hy.2 i h).symm

theorem actual_mixed_basis {X : M.obj} (xs : ∀ z, M.mem z X ↔ Mixed M z) :
    ∃ B, @IU4101.Basic M.obj (membership M) M.omega X B ∧
      ∀ w : N M, ∀ z, @IU4102.row M.obj (membership M) B w.v z ↔ M.mem z X ∧ Matches z w := by
  obtain ⟨B,gb,eq⟩ := graph_exact M.omega (P:=fun z : M.obj => IU4102.sub z X)
    (neighborhood_code X (Num.norm (V.root M))) (fun i _ z h => ((neighborhood_spec X _ _).mp h).1)
  have rows (w : N M) (z : M.obj) : IU4102.row B w.v z ↔ M.mem z X ∧ Matches z w := by
    unfold IU4102.row
    simp only [eq,w.ok,true_and,asN_v,exists_eq_left]
    exact neighborhood_spec X w z
  refine ⟨B,⟨gb,fun z zx => ?_,fun x y xx yy h => ?_⟩,rows⟩
  · let w := prefixWords z 0
    exact ⟨w.v,w.ok,(rows w z).mpr ⟨zx,prefix_matches ((xs z).mp zx) 0⟩⟩
  · have ax := (xs x).mp xx
    have ay := (xs y).mp yy
    have h' (n : N M) : Matches y (prefixWords x n) :=
      ((rows _ _).mp ((h _ (prefixWords x n).ok).mp
        ((rows _ _).mpr ⟨xx,prefix_matches ax n⟩))).2
    have a : naturalPart x = naturalPart y :=
      funext (fun i => (prefix_read x y (S i) ax (h' (S i))).1 i (next i))
    have b : binaryPart x = binaryPart y :=
      Real.by_bit (fun i => (prefix_read x y (S i) ax (h' (S i))).2 i (next i))
    have c : firstObj x = firstObj y := ((parts ax).2).eq (a.symm ▸ (parts ay).2)
    exact (parts ax).1.trans (by rw [c,b]; exact (parts ay).1.symm)



/-- Genuine dense-Cantor chart for the mixed internal product. Both
    chart graph and neighborhood enumerator are actual model sets.
    Nonstandard internal finite lengths are permitted in both bases. -/
theorem actual_mixed_chart (M : Model.{u}) :
    ∃ X B G a, (∀ z, M.mem z X ↔ Mixed M z) ∧
      IU4101.Basic M.omega X B ∧
      (∀ w : N M, ∀ z, IU4102.row B w.v z ↔ M.mem z X ∧ Matches z w) ∧
      Chart X B G a ∧ DenseChart G ∧
      ∀ x : Real M, M.mem x.v G ↔ Valid x := by
  obtain ⟨X,Xs⟩ := actual_mixed M
  obtain ⟨B,bB,rB⟩ := actual_mixed_basis Xs
  obtain ⟨G,subG,dG,rG⟩ := actual_image M
  have d : V (base M) (fun z => (mixedPack z).v) :=
    (pack_code (FnV.rd (first_code (V.root M))) (RV.view (second_code (V.root M)))).v
  have pIn (z : M.obj) (hz : M.mem z X) : Inside (naturalPart z) :=
    ⟨_,(parts ((Xs z).mp hz)).2⟩
  obtain ⟨a,ga,ea⟩ := graph_exact X (P:=IU4102.el G) d (fun z hz =>
    (rG (mixedPack z)).mpr (pack_valid (pIn z hz) (binaryPart z)))
  have decode {z : M.obj} {p : Real M} (e : IU4102.val a z p.v) :
      numeral p = naturalPart z ∧ tails p = binaryPart z := by
    obtain ⟨hz,h⟩ := (ea z p.v).mp e
    have ep : p = mixedPack z := Real.ext h
    rw [ep]
    exact ⟨numeral_pack (pIn z hz) _,tails_pack (pIn z hz) _⟩
  refine ⟨X,B,G,a,Xs,bB,rB,⟨ga,?_,?_,subG,?_,?_⟩,dG,rG⟩
  · intro z hz
    let p : Real M := ⟨z,(M.power_spec _ _).mp (subG z hz)⟩
    let f : M.obj := M.ordered (graphOf (numeral p)) (tails p).v
    have fX : M.mem f X := (Xs f).mpr
      ⟨_,_,rfl,by rw [(numeral_inside p).graph.fun_eq]; exact (numeral_inside p).graph,
        (M.power_spec _ _).mpr (tails p).sub⟩
    refine ⟨f,(ea f z).mpr ⟨fX,?_⟩⟩
    have ⟨u,v⟩ := originalParts (numeral_inside p) (tails p)
    change p.v = (pack (naturalPart f) (binaryPart f)).v
    rw [u,v,pack_unpack ((rG p).mp hz)]
  · intro x y z xz yz
    have hx := (ea _ _).mp xz
    have hy := (ea _ _).mp yz
    let p : Real M := ⟨z,(M.power_spec _ _).mp (subG _ (IU4103.typed ga xz).2)⟩
    have ⟨x1,x2⟩ := decode (p:=p) xz
    have ⟨y1,y2⟩ := decode (p:=p) yz
    have a1 := x1.symm.trans y1
    have a2 := x2.symm.trans y2
    have xp := parts ((Xs x).mp hx.1)
    have yp := parts ((Xs y).mp hy.1)
    have e : firstObj x = firstObj y := xp.2.eq (a1.symm ▸ yp.2)
    exact xp.1.trans (by rw [e,a2]; exact yp.1.symm)
  · intro x p w xp pw
    have hx := (ea _ _).mp xp
    let i := prefixWords x (lo w)
    refine ⟨i,(rB _ _).mpr ⟨hx.1,prefix_matches ((Xs x).mp hx.1) _⟩,fun y q yq yi => ?_⟩
    have hy := (ea _ _).mp yq
    obtain ⟨np,bp⟩ := prefix_read x y _ ((Xs x).mp hx.1) ((rB _ _).mp yi).2
    have e := pack_agree (pIn x hx.1) (pIn y hy.1) np bp
    have ep : p = mixedPack x := Real.ext hx.2
    have eq : q = mixedPack y := Real.ext hy.2
    change IU4101Cantor.Agree (mixedPack x) (mixedPack y) (lo w) at e
    rw [←ep,←eq] at e
    exact fun j hj => (e j hj).symm.trans (pw j hj)
  · intro x p i xp xi
    have hpG := (IU4103.typed ga xp).2
    obtain ⟨nx,bx⟩ := decode xp
    let l := plus (lo (lo i)) (lo (hi i))
    obtain ⟨m,h⟩ := unpack_agree ((rG p).mp hpG) l
    let w := tab m (bit p)
    have pw : Fits p w := by
      intro j hj
      change j < lo (tab m (bit p)) at hj
      rw [lo_tab] at hj
      rw [look_tab (bitIn _) hj,bit_bool]
    refine ⟨w,pw,fun y q yq qw => ?_⟩
    have a' : IU4101Cantor.Agree p q m := by
      intro j hj
      have k : j < lo w := by rw [lo_tab]; exact hj
      exact (pw j k).trans (qw j k).symm
    obtain ⟨ny,by'⟩ := decode yq
    obtain ⟨e,f⟩ := h q a'
    rw [nx,ny] at e
    rw [bx,by'] at f
    obtain ⟨_,xe,xf⟩ := (rB _ _).mp xi
    exact (rB _ _).mpr ⟨(ea _ _).mp yq |>.1,
      fun j hj => (e j (tll hj (leP _ _))).symm.trans (xe j hj),
      fun j hj => (f j (tll hj (leQ _ _))).symm.trans (xf j hj)⟩



private def markerOpen (i : N M) :=
  pick M.empty (fun U => ∀ z, M.mem z U ↔
    M.mem z (cantor M) ∧ ∃ j : N M, mark (view M z) i j)

private theorem marker_open_spec (i : N M) (z : M.obj) :
    M.mem z (markerOpen i) ↔ M.mem z (cantor M) ∧ ∃ j : N M, mark (view M z) i j := by
  have d : D (base M) (fun x => ∃ j : N M, mark (view M x) i j) := by
    apply D.exN
    exact mark_code (RV.view (V.root M).up) (Num.const i) (Num.norm (V.last (base M)))
  obtain ⟨U,h⟩ := sep (cantor M) d
  have e : markerOpen i = U := pick_spec h (fun Z hZ => M.ext _ _ fun z => (hZ z).trans (h z).symm)
  rw [e,h]

private theorem marker_open_code {i : Γ → N M} (di : Num A i) :
    V A (fun t => markerOpen (i t)) := by
  apply V.pick (r:= fun t U => ∀ z, M.mem z U ↔
    M.mem z (cantor M) ∧ ∃ j : N M, mark (view M z) (i t) j) (V.const M.empty)
  apply D.all
  let z := V.last A.up
  refine (z.mem (V.last A).up).iff ((z.mem (V.const _)).and ?_)
  apply D.exN
  exact mark_code (RV.view z.up) di.up.up.up (Num.norm (V.last A.up.up))

private theorem marker_open_dense (i : N M) : IU4101Cantor.DenseOpen M (markerOpen i) := by
  refine ⟨fun z h => ((marker_open_spec i z).mp h).1,?_,?_⟩
  · intro x hx
    obtain ⟨_,j,h⟩ := (marker_open_spec i x.v).mp hx
    rw [view_eq] at h
    let n := S (cp i j)
    let w := tab n (bit x)
    have pw : Fits x w := by
      intro k hk
      change k < lo (tab n (bit x)) at hk
      rw [lo_tab] at hk
      rw [look_tab (bitIn _) hk,bit_bool]
    refine ⟨w,pw,fun y yw => (marker_open_spec i y.v).mpr ⟨(M.power_spec _ _).mpr y.sub,j,?_⟩⟩
    rw [view_eq]
    have hk : cp i j < lo w := by rw [lo_tab]; exact next _
    exact ((yw _ hk).trans (pw _ hk).symm).trans h
  · intro w
    obtain ⟨x,a,b⟩ := valid_dense w
    exact ⟨x,a,(marker_open_spec i x.v).mpr ⟨(M.power_spec _ _).mpr x.sub,by simpa only [view_eq] using b i⟩⟩

/-- The genuine chart image has one actual internal bank of all dense
    open lane-marker tests, with their exact intersection. -/
theorem actual_image_core {G : M.obj} (g : M.sub G (cantor M))
    (e : ∀ x : Real M, M.mem x.v G ↔ Valid x) : IU4101Cantor.CodedCore M G := by
  obtain ⟨U,u,ue⟩ := graph_exists_on M.omega (B:=fun S => M.sub S (cantor M))
    (marker_open_code (Num.norm (V.root M))) (fun i _ => (marker_open_dense (asN M i)).1)
  have r (i : N M) : read M U i.v = markerOpen i := by
    simpa only [asN_v] using read_spec u (ue i.v i.ok)
  refine ⟨g,U,u,fun i => r i ▸ marker_open_dense i,fun z => ?_⟩
  constructor
  · intro hz
    let x : Real M := ⟨z,(M.power_spec _ _).mp (g z hz)⟩
    exact ⟨g z hz,fun i => (r i).symm ▸ (marker_open_spec i z).mpr ⟨g z hz,
      by simpa only [show view M z = x from view_eq x] using (e x).mp hz i⟩⟩
  · rintro ⟨zK,h⟩
    let x : Real M := ⟨z,(M.power_spec _ _).mp zK⟩
    apply (e x).mpr
    intro i
    have q := ((marker_open_spec i z).mp (r i ▸ h i)).2
    rwa [show view M z = x from view_eq x] at q


end IU4101DenseMixed
