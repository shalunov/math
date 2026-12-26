import IU311InternalShapeSpools
import IU622Dense

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4600

def prefixDigits (w : N M) (a : Real M) (i : N M) :=
  if i < lo w then bool (look w i) else bit a (offset (lo w) i)

theorem prefixDigits_num {Γ : Type u} {A : Ctx M Γ} {w i : Γ → N M} {a : Γ → Real M}
    (hw : Num A w) (hi : Num A i) (ha : RV A a) :
    Num A (fun s => prefixDigits (w s) (a s) (i s)) := by
  unfold prefixDigits offset
  apply Num.cond
  · fd
  · exact (hw.look hi).bool
  · apply ha.bit.call
    apply Num.pick
    fd

theorem prefixDigits_inside (w : N M) (a : Real M) : Inside (prefixDigits w a) :=
  graph_exists (prefixDigits_num (Num.const w) (Num.norm (V.root M)) (RV.const a))

def prependReal (w : N M) (a : Real M) : Real M := tape (prefixDigits w a)

theorem prepend_rv {Γ : Type u} {A : Ctx M Γ} {w : Γ → N M} {a : Γ → Real M}
    (hw : Num A w) (ha : RV A a) : RV A (fun s => prependReal (w s) (a s)) := by
  apply FnV.tape
  exact prefixDigits_num hw.up (Num.norm (V.last A)) ha.up

theorem prepend_bit (w : N M) (a : Real M) (i : N M) : bit (prependReal w a) i = prefixDigits w a i := by
  rw [prependReal,(prefixDigits_inside w a).bit_tape]
  unfold prefixDigits
  split
  · exact bb _
  · exact bit_bool _ _

theorem prepend_in_cyl (w : N M) (a : Real M) : IU821FO.InCyl (prependReal w a) w := by
  intro i h
  rw [prepend_bit,prefixDigits,ite_eq_left h]

theorem prepend_tail (w : N M) (a : Real M) (i : N M) : bit (prependReal w a) (plus (lo w) i) = bit a i := by
  rw [prepend_bit,prefixDigits,ite_eq_right (fun h => ir _ (tll h (leP _ _))),offset_eq]

def dropPrefix (w : N M) (a : Real M) : Real M := tape (fun i => bit a (plus (lo w) i))

theorem dropPrefix_rv {Γ : Type u} {A : Ctx M Γ} {w : Γ → N M} {a : Γ → Real M}
    (hw : Num A w) (ha : RV A a) : RV A (fun s => dropPrefix (w s) (a s)) := by
  apply FnV.tape
  exact ha.up.bit.call (hw.up.lo.add (Num.norm (V.last A)))

theorem dropPrefix_bit (w : N M) (a : Real M) (i : N M) :
    bit (dropPrefix w a) i = bit a (plus (lo w) i) := by
  have h : Inside (fun k => bit a (plus (lo w) k)) :=
    graph_exists ((RV.const a).bit.call ((Num.const (lo w)).add (Num.norm (V.root M))))
  exact (h.bit_tape i).trans (bit_bool _ _)

theorem drop_after_prepend (w : N M) (a : Real M) : dropPrefix w (prependReal w a) = a :=
  Real.by_bit fun _i => (dropPrefix_bit _ _ _).trans (prepend_tail _ _ _)

theorem prepend_after_drop (w : N M) {a : Real M} (h : IU821FO.InCyl a w) :
    prependReal w (dropPrefix w a) = a := by
  apply Real.by_bit
  intro i
  rcases split_sum (lo w) (S i) i (llt (leQ _ _) (strictR _ (next i))) with hi | ⟨k,_,hk⟩
  · exact (prepend_in_cyl w _ _ hi).trans (h i hi).symm
  · rw [hk,prepend_tail,dropPrefix_bit]

theorem prepend_injective (w : N M) {a b : Real M} (h : prependReal w a = prependReal w b) : a = b :=
  (drop_after_prepend w a).symm.trans ((congrArg (dropPrefix w) h).trans (drop_after_prepend w b))

theorem prepend_agree (w : N M) {a b : Real M} {n : N M} (h : IU821FO.Agree a b n) :
    IU821FO.Agree (prependReal w a) (prependReal w b) (plus (lo w) n) := by
  intro i hi
  rcases split_sum (lo w) n i hi with p|⟨k,hk,ek⟩
  · exact (prepend_in_cyl w a _ p).trans (prepend_in_cyl w b _ p).symm
  · rw [ek,prepend_tail,prepend_tail,h k hk]

theorem dropPrefix_agree (w : N M) {a b : Real M} {n : N M}
    (h : IU821FO.Agree a b (plus (lo w) n)) : IU821FO.Agree (dropPrefix w a) (dropPrefix w b) n := by
  intro i hi
  rw [dropPrefix_bit,dropPrefix_bit]
  exact h _ (strictR _ hi)

def oneAt (k : N M) : Real M := ⟨M.singleton k.v,fun _z h =>
  ((singleton_iff_value _ _ _).mp h).symm ▸ k.ok⟩
def prefixTag (k : N M) := IU821FO.Cyl (oneAt k) (S k)

theorem prefixTag_rv {Γ : Type u} {A : Ctx M Γ} {k : Γ → N M} (hk : Num A k) :
    Num A (fun s => prefixTag (k s)) := by
  unfold prefixTag IU821FO.Cyl
  apply Num.tab hk.s
  have h : RV A (fun s => oneAt (k s)) := by
    change V A (fun s => M.pair (k s).v (k s).v)
    exact hk.v.pair hk.v
  exact h.up.bit.call (Num.norm (V.last A))

theorem prefixTag_disjoint {i j : N M} (h : i ≠ j) {a : Real M}
    (x : IU821FO.InCyl a (prefixTag i)) (y : IU821FO.InCyl a (prefixTag j)) : False := by
  have sep {i j : N M} (ij : i < j) (hx : IU821FO.InCyl a (prefixTag i))
      (hy : IU821FO.InCyl a (prefixTag j)) : False := by
    have ei := IU821FO.agreeCyl hx i (next i)
    have ej := IU821FO.agreeCyl hy i (tll ij (.inr (next j)))
    have fi : M.mem i.v (oneAt i).v := (singleton_iff_value _ _ _).mpr rfl
    have fj : ¬ M.mem i.v (oneAt j).v := fun h => (ne_of_lt ij)
      (N.ext ((singleton_iff_value _ _ _).mp h))
    rw [IU821FO.bit_one.mpr fi] at ei
    have z : bit (oneAt j) i = 0 := ite_eq_right fj
    rw [z] at ej
    exact (sn 0) (ei.trans ej.symm)
  rcases split_lt i j with ij | ji
  · exact sep ij x y
  · rcases ji with e | e
    · exact h e.symm
    · exact sep e y x

def pushWord (w v : N M) : N M :=
  IU823FO.tab (plus (lo w) (lo v)) (fun i => if i < lo w then look w i else look v (offset (lo w) i))
def pullWord (w z : N M) : N M :=
  IU823FO.tab (offset (lo w) (lo z)) (fun i => look z (plus (lo w) i))

theorem numOffset {Γ : Type u} {A : Ctx M Γ} {n i : Γ → N M} (hn : Num A n) (hi : Num A i) :
    Num A (fun s => offset (n s) (i s)) := by
  unfold offset
  exact Num.pick (hi.up.eq (hn.up.add (Num.norm (V.last A))))

theorem vPushWord {Γ : Type u} {A : Ctx M Γ} {p v : Γ → N M} (hp : Num A p) (hv : Num A v) :
    Num A (fun s => pushWord (p s) (v s)) := by
  unfold pushWord
  apply Num.tab (hp.lo.add hv.lo)
  let i := Num.norm (V.last A)
  exact Num.cond (i.lt hp.up.lo) (hp.up.look i) (hv.up.look (numOffset hp.up.lo i))

theorem vPullWord {Γ : Type u} {A : Ctx M Γ} {p z : Γ → N M} (hp : Num A p) (hz : Num A z) :
    Num A (fun s => pullWord (p s) (z s)) := by
  unfold pullWord
  apply Num.tab (numOffset hp.lo hz.lo)
  exact hz.up.look (hp.up.lo.add (Num.norm (V.last A)))


theorem pushDigits_inside (p v : N M) :
    Inside (fun i => if i < lo p then look p i else look v (offset (lo p) i)) := by
  let i := Num.norm (V.root M)
  let a := Num.const (A:=base M) p
  let b := Num.const (A:=base M) v
  exact graph_exists (Num.cond (i.lt a.lo) (a.look i) (b.look (numOffset a.lo i)))

theorem pullDigits_inside (p z : N M) : Inside (fun i => look z (plus (lo p) i)) := by
  exact graph_exists ((Num.const z).look ((Num.const (lo p)).add (Num.norm (V.root M))))

theorem push_length (w v : N M) : lo (pushWord w v) = plus (lo w) (lo v) :=
  lo_tab _ _
theorem pull_length (w z : N M) : lo (pullWord w z) = offset (lo w) (lo z) :=
  lo_tab _ _

theorem recover_offset {a k : N M} (h : a ≤ k) : plus a (offset a k) = k := by
  rcases split_sum a (S k) k (llt (leQ _ _) (strictR a (next k))) with small | ⟨i,_,eq⟩
  · exact (ir _ (tll small h)).elim
  · rw [eq,offset_eq]

theorem word_push_prefix (p v : N M) : Pre p (pushWord p v) := by
  refine ⟨by rw [push_length]; exact leP _ _,fun i hi => ?_⟩
  have hh := tll hi (leP (lo p) (lo v))
  unfold pushWord
  rw [look_tab (pushDigits_inside p v) hh,ite_eq_left hi]

theorem word_pull_grows {p v z : N M} (hz : Pre (pushWord p v) z) : Pre v (pullWord p z) := by
  have pz : lo p ≤ lo z := ll (word_push_prefix p v).1 hz.1
  have leV : lo v ≤ offset (lo p) (lo z) := by
    rcases total (lo v) (offset (lo p) (lo z)) with tiny | huge
    · exact tiny
    · have ee := strictR (lo p) huge
      rw [recover_offset pz] at ee
      have he := hz.1
      rw [push_length] at he
      exact (ir _ (tll ee he)).elim
  refine ⟨by rwa [pull_length],fun i hi => ?_⟩
  have ii := strictR (lo p) hi
  have hh : plus (lo p) i < lo (pushWord p v) := by rwa [push_length]
  have ee := hz.2 _ hh
  have hn : ¬ plus (lo p) i < lo p := fun h => ir _ (tll h (leP _ _))
  change look v i = look (IU823FO.tab _ _) i
  rw [look_tab (pullDigits_inside p z) (tll hi leV),← ee]
  unfold pushWord
  rw [look_tab (pushDigits_inside p v) ii,ite_eq_right hn,offset_eq]

theorem prepend_meets_pulled {p z : N M} (pz : Pre p z) {a : Real M}
    (h : IU821FO.InCyl a (pullWord p z)) : IU821FO.InCyl (prependReal p a) z := by
  intro i hi
  have len := recover_offset pz.1
  have he : i < plus (lo p) (offset (lo p) (lo z)) := by simpa only [len]
  rcases split_sum (lo p) (offset (lo p) (lo z)) i he with first | ⟨k,hk,ek⟩
  · exact (prepend_in_cyl p a i first).trans (congrArg bool (pz.2 i first))
  · have hh : k < lo (pullWord p z) := by rwa [pull_length]
    have ee := h k hh
    unfold pullWord at ee
    rw [look_tab (pullDigits_inside p z) hk] at ee
    rw [ek,prepend_tail,ee]


def pushBox (m p v : N M) :=
  IU823FO.tab (S m) (fun i => pushWord (look p i) (look v i))
def pullBox (m p z : N M) :=
  IU823FO.tab (S m) (fun i => pullWord (look p i) (look z i))

theorem pushBox_at {m p v i : N M} (hi : i < S m) :
    look (pushBox m p v) i = pushWord (look p i) (look v i) := by
  have num : Num (base M) (asN M) := Num.norm (V.root M)
  have ins : Inside (fun i => pushWord (look p i) (look v i)) :=
    graph_exists (vPushWord (p:=fun z => look p (asN M z)) (v:=fun z => look v (asN M z))
      ((Num.const p).look num) ((Num.const v).look num))
  exact look_tab ins hi

theorem pullBox_at {m p z i : N M} (hi : i < S m) :
    look (pullBox m p z) i = pullWord (look p i) (look z i) := by
  have num : Num (base M) (asN M) := Num.norm (V.root M)
  have ins : Inside (fun i => pullWord (look p i) (look z i)) :=
    graph_exists (vPullWord (p:=fun z => look p (asN M z)) (z:=fun y => look z (asN M y))
      ((Num.const p).look num) ((Num.const z).look num))
  exact look_tab ins hi


def PrefixWitness (M : Model.{u}) (W code : M.obj) (m j v z : N M) :=
  code = M.ordered (cp m j).v v.v ∧ IU622F.Cell W m (lo j) z ∧
  ∀ i, i < S m → Pre (look (hi j) i) (look z i) ∧
    look v i = pullWord (look (hi j) i) (look z i)

theorem dPrefixWitness {Γ : Type u} {A : Ctx M Γ} (W : M.obj) {code : Γ → M.obj}
    {m j v z : Γ → N M} (hc : V A code) (hm : Num A m) (hj : Num A j)
    (hv : Num A v) (hz : Num A z) : D A (fun s => PrefixWitness M W (code s) (m s) (j s) (v s) (z s)) := by
  unfold PrefixWitness IU622F.Cell Sets.atPair
  apply D.and (hc.eq ((hm.cp hj).v.ord hv.v))
  apply D.and (((hm.cp hj.lo).v.ord hz.v).mem (V.const _))
  apply D.allN
  let ni := Num.norm (V.last A)
  apply D.imp (ni.lt hm.up.s)
  let np := hj.up.hi.look ni
  let nz := hz.up.look ni
  exact (D.pre np nz).and ((hv.up.look ni).eq (vPullWord np nz))

def prefixTable (M : Model.{u}) (W : M.obj) :=
  cut M (PairBound M M.omega M.omega) fun code =>
    ∃ m j v z : N M, PrefixWitness M W code m j v z

theorem prefixTable_def (W : M.obj) :
    D (base M) (fun code => ∃ m j v z : N M, PrefixWitness M W code m j v z) := by
  apply D.exN
  apply D.exN
  apply D.exN
  apply D.exN
  apply dPrefixWitness W <;> fo

theorem prefixTable_exact (W : M.obj) (m j v : N M) :
    IU622F.Cell (prefixTable M W) m j v ↔
      ∃ z, IU622F.Cell W m (lo j) z ∧
        ∀ i, i < S m → Pre (look (hi j) i) (look z i) ∧
          look v i = pullWord (look (hi j) i) (look z i) := by
  change M.mem (M.ordered (cp m j).v v.v) (prefixTable M W) ↔ _
  unfold prefixTable
  rw [mem_cut _ (prefixTable_def W)]
  constructor
  · rintro ⟨_,a,b,c,z,h,hz,q⟩
    obtain ⟨r,s⟩ := op_inj h
    have ec : v = c := N.ext s
    have ab : cp m j = cp a b := N.ext r
    have a' : m = a := by simpa only [lo_cp] using congrArg lo ab
    have b' : j = b := by simpa only [hi_cp] using congrArg hi ab
    subst a
    subst b
    subst c
    exact ⟨z,hz,q⟩
  · rintro ⟨z,hz,q⟩
    exact ⟨pair_mem (cp m j).ok v.ok,m,j,v,z,rfl,hz,q⟩

/-- Exact closure of the public internal Mycielski table under every
finite family of genuine prefix insertions, on the same natural-word
carrier and with all arities simultaneous. -/
theorem prefixTable_dense {W : M.obj} (h : IU622F.Dense W) :
    IU622F.Dense (prefixTable M W) := by
  intro m j v
  let p := hi j
  obtain ⟨z,hz,st⟩ := h m (lo j) (pushBox m p v)
  have st' (i : N M) (hi : i < S m) : Pre (pushWord (look p i) (look v i)) (look z i) := by
    simpa only [pushBox_at hi] using st i hi
  refine ⟨pullBox m p z,(prefixTable_exact W m j _).mpr ⟨z,hz,fun i hi =>
    ⟨(word_push_prefix _ _).trans (st' i hi),pullBox_at hi⟩⟩,?_⟩
  intro i hi
  exact (pullBox_at hi).symm ▸ word_pull_grows (st' i hi)

theorem prefixTable_reads {W : M.obj} {m j v : N M}
    (h : IU622F.Cell (prefixTable M W) m j v)
    (a : N M → Real M) (hits : ∀ i, i < S m → IU821FO.InCyl (a i) (look v i)) :
    ∃ z, IU622F.Cell W m (lo j) z ∧
      ∀ i, i < S m → IU821FO.InCyl (prependReal (look (hi j) i) (a i)) (look z i) := by
  obtain ⟨z,hz,ro⟩ := (prefixTable_exact W m j v).mp h
  exact ⟨z,hz,fun i hi => prepend_meets_pulled (ro i hi).1 ((ro i hi).2 ▸ hits i hi)⟩

def WordDifferent (a b : N M) :=
  ∃ i, i < lo a ∧ i < lo b ∧ bool (look a i) ≠ bool (look b i)

theorem different_cylinders {a b : N M} (h : WordDifferent a b) {x : Real M}
    (ha : IU821FO.InCyl x a) (hb : IU821FO.InCyl x b) : False := by
  obtain ⟨i,ia,ib,ne⟩ := h
  exact ne ((ha i ia).symm.trans (hb i ib))

def sepWord (w k b : N M) := put w (IU823FO.tab (S k) (fun _ => b))

theorem sepWord_length {w k b : N M} (h : lo w ≤ k) : lo (sepWord w k b) = S k := by
  unfold sepWord
  rw [size_put,stop,lo_tab,ite_eq_left (llt h (next _))]

theorem sepWord_at {w k b : N M} (h : lo w ≤ k) : look (sepWord w k b) k = b := by
  have s : k < lo (sepWord w k b) := by rw [sepWord_length h]; exact next _
  unfold sepWord at s ⊢
  rw [look_put s,ite_eq_right (fun p => ir _ (tll p h)),
    look_tab (graph_exists (Num.const _)) (next k)]

theorem separate_words (a b : N M) : ∃ w z, Pre a w ∧ Pre b z ∧ WordDifferent w z := by
  let k := plus (lo a) (lo b)
  let w := sepWord a k 0
  let z := sepWord b k 1
  have ak : lo a ≤ k := leP _ _
  have bk : lo b ≤ k := leQ _ _
  refine ⟨w,z,prePut _ _,prePut _ _,k,?_,?_,?_⟩
  · change k < lo (sepWord a k 0)
    rw [sepWord_length ak]
    exact next _
  · change k < lo (sepWord b k 1)
    rw [sepWord_length bk]
    exact next _
  · change bool (look (sepWord a k 0) k) ≠ bool (look (sepWord b k 1) k)
    rw [sepWord_at ak,sepWord_at bk,b0,b1]
    exact Ne.symm (sn 0)

theorem dWordDifferent {Γ : Type u} {A : Ctx M Γ} {a b : Γ → N M}
    (ha : Num A a) (hb : Num A b) : D A (fun s => WordDifferent (a s) (b s)) := by
  unfold WordDifferent
  apply D.exN
  let i := Num.norm (V.last A)
  exact (i.lt ha.up.lo).and ((i.lt hb.up.lo).and ((ha.up.look i).bool.eq (hb.up.look i).bool).neg)

def diagValid (M : Model.{u}) (W : M.obj) (m j v : N M) :=
  (lo j = 0 ∧ IU622F.Cell W m (hi j) v) ∨
    (lo j ≠ 0 ∧ (m = 1 → WordDifferent (look v 0) (look v 1)))

theorem dDiagValid {Γ : Type u} {A : Ctx M Γ} (W : M.obj) {m j v : Γ → N M}
    (hm : Num A m) (hj : Num A j) (hv : Num A v) : D A (fun s => diagValid M W (m s) (j s) (v s)) := by
  unfold diagValid IU622F.Cell Sets.atPair
  let dj := hj.lo.eq (Num.const 0)
  exact (dj.and (((hm.cp hj.hi).v.ord hv.v).mem (V.const _))).or
    (dj.neg.and ((hm.eq (Num.const 1)).imp
      (dWordDifferent (hv.look (Num.const 0)) (hv.look (Num.const 1)))))

def separatedDenseTable (M : Model.{u}) (W : M.obj) :=
  cut M (PairBound M M.omega M.omega) fun code => ∃ m j v : N M,
    code = M.ordered (cp m j).v v.v ∧ diagValid M W m j v

theorem separatedDenseTable_exact (W : M.obj) (m j v : N M) :
    IU622F.Cell (separatedDenseTable M W) m j v ↔ diagValid M W m j v := by
  change M.mem (M.ordered (cp m j).v v.v) (separatedDenseTable M W) ↔ _
  unfold separatedDenseTable
  have dd : D (base M) (fun code => ∃ m j v : N M,
      code = M.ordered (cp m j).v v.v ∧ diagValid M W m j v) := by
    apply D.exN
    apply D.exN
    apply D.exN
    apply D.and
    · obj311
    · apply dDiagValid W <;> fo
  rw [mem_cut _ dd]
  constructor
  · rintro ⟨_,a,b,c,h,hv⟩
    obtain ⟨r,s⟩ := op_inj h
    have ec : v = c := N.ext s
    have ab : cp m j = cp a b := N.ext r
    have a' : m = a := by simpa only [lo_cp] using congrArg lo ab
    have b' : j = b := by simpa only [hi_cp] using congrArg hi ab
    subst a
    subst b
    subst c
    exact hv
  · exact fun h => ⟨pair_mem (cp m j).ok v.ok,m,j,v,rfl,h⟩

theorem separatedDenseTable_dense {W : M.obj} (h : IU622F.Dense W) :
    IU622F.Dense (separatedDenseTable M W) := by
  intro m j v
  by_cases e : lo j = 0
  · obtain ⟨z,hz,ext⟩ := h m (hi j) v
    exact ⟨z,(separatedDenseTable_exact W m j z).mpr (.inl ⟨e,hz⟩),ext⟩
  · by_cases ee : m = 1
    · subst m
      obtain ⟨w,z,hw,hz,sep⟩ := separate_words (look v 0) (look v 1)
      let fw (i : N M) := if i = 0 then w else z
      have hw' : Inside fw := graph_exists (by unfold fw; apply Num.cond <;> fo)
      let box := IU823FO.tab (S 1) fw
      have read0 : look box 0 = w := by
        rw [show box = IU823FO.tab (S 1) fw from rfl,look_tab hw' (ltS.mpr (zle _))]
        exact ite_eq_left rfl
      have read1 : look box 1 = z := by
        rw [show box = IU823FO.tab (S 1) fw from rfl,look_tab hw' (next _)]
        exact ite_eq_right (sn 0)
      refine ⟨box,(separatedDenseTable_exact W 1 j box).mpr (.inr ⟨e,fun _ => ?_⟩),?_⟩
      · rwa [read0,read1]
      · intro i hi
        rcases ltS.mp hi with rfl | ilt
        · rwa [read1]
        · rcases ltS.mp ilt with rfl | absurd
          · rwa [read0]
          · exact (lt0 _ absurd).elim
    · exact ⟨v,(separatedDenseTable_exact W m j v).mpr (.inr ⟨e,fun h => (ee h).elim⟩),
       fun i _ => Pre.refl _⟩

theorem separatedDenseTable_original {W : M.obj} {m j v : N M}
    (h : IU622F.Cell (separatedDenseTable M W) m (cp 0 j) v) : IU622F.Cell W m j v := by
  have z := (separatedDenseTable_exact W m (cp 0 j) v).mp h
  unfold diagValid at z
  rw [lo_cp,hi_cp] at z
  exact z.elim And.right (fun k => (k.1 rfl).elim)

theorem separatedDenseTable_pair {W : M.obj} {v : N M}
    (h : IU622F.Cell (separatedDenseTable M W) 1 (cp 1 0) v) :
    WordDifferent (look v 0) (look v 1) := by
  have z := (separatedDenseTable_exact W 1 (cp 1 0) v).mp h
  unfold diagValid at z
  rw [lo_cp,hi_cp] at z
  exact z.elim (fun k => (sn 0 k.1).elim) (fun k => k.2 rfl)

end IU311Internal

#print axioms IU311Internal.prefixTable_dense
#print axioms IU311Internal.separatedDenseTable_dense
