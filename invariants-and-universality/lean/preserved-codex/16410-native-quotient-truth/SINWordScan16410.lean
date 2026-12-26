import SINNeighborhood16410

/-! Genuine internal finite product words for the SIN chain construction.
Lengths range over the given model's omega, not the metatheory's naturals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

private def ProductStep (M : ZFCModel.{0}) (m x y z : M.obj) : Prop :=
  ∃ k, k = M.ordered x y ∧ M.atPair m k z

private theorem dProductStep (M : ZFCModel.{0}) (m x y z : Nat) :
    M.D (fun s => ProductStep M (s m) (s x) (s y) (s z)) := by
  unfold ProductStep
  sets16410

private theorem product_step_iff (G : GroupCode M) {x y z : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    ProductStep M G.mul x y z ↔ G.prod x y = z := by
  obtain ⟨P,hP,map⟩ := G.binary
  constructor
  · rintro ⟨_,rfl,e⟩
    exact map_at map e
  · rintro rfl
    exact ⟨_,rfl,(map.2 _ ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)).2⟩

private def Factor (M : ZFCModel.{0}) (l n e i x : M.obj) : Prop :=
  (M.mem i n ∧ M.atPair l i x) ∨ (¬M.mem i n ∧ x = e)

private theorem dFactor (M : ZFCModel.{0}) (l n e i x : Nat) :
    M.D (fun s => Factor M (s l) (s n) (s e) (s i) (s x)) := by
  unfold Factor
  sets16410

private def WordTransition (M : ZFCModel.{0}) (m l n e x y : M.obj) : Prop :=
  ∃ i z j w a, x = M.ordered i z ∧ y = M.ordered j w ∧ j = M.succ i ∧
    Factor M l n e i a ∧ ProductStep M m z a w

private theorem dWordTransition (M : ZFCModel.{0}) (m l n e x y : Nat) :
    M.D (fun s => WordTransition M (s m) (s l) (s n) (s e) (s x) (s y)) := by
  unfold WordTransition
  repeat first | apply dFactor | apply dProductStep | apply D.some | apply D.both |
    apply D.orderedEq | apply D.succEq

private noncomputable def entry (G : GroupCode M) (l n i : M.obj) : M.obj := by
  classical
  exact if M.mem i n then M.app l i else G.id

private theorem word_transition (G : GroupCode M) {l n P : M.obj} (L : M.Map l n G.carrier)
    (hP : M.Product M.omega G.carrier P) :
    ∃ f, M.Map f P P ∧ ∀ i z, M.mem i M.omega → M.mem z G.carrier →
      M.app f (M.ordered i z) =
        M.ordered (M.succ i) (G.prod z (entry G l n i)) := by
  classical
  let env := push G.mul (push l (push n (M.env G.id)))
  obtain ⟨r,hr⟩ := M.relate P P env
    (fun s => WordTransition M (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (dWordTransition M 5 6 7 8 0 1)
  change M.Rel P P r (WordTransition M G.mul l n G.id) at hr
  obtain ⟨f,hf,read⟩ := select hr (fun x hx => by
    obtain ⟨i,z,hi,hz,rfl⟩ := (hP x).mp hx
    by_cases hn : M.mem i n
    · have ha := (L.2 i hn).1
      exact ⟨_,(hP _).mpr ⟨M.succ i,_,M.laws.infinity.1.2 i hi,product_mem G hz ha,rfl⟩,
        i,z,M.succ i,_,M.app l i,rfl,rfl,rfl,.inl ⟨hn,(L.2 i hn).2⟩,(product_step_iff G hz ha).mpr rfl⟩
    · exact ⟨_,(hP _).mpr ⟨M.succ i,_,M.laws.infinity.1.2 i hi,product_mem G hz G.unit_mem,rfl⟩,
        i,z,M.succ i,_,G.id,rfl,rfl,rfl,.inr ⟨hn,rfl⟩,(product_step_iff G hz G.unit_mem).mpr rfl⟩)
  refine ⟨f,hf,fun i z hi hz => ?_⟩
  obtain ⟨j,v,_,w,a,eq,fy,rfl,fac,mul⟩ := read _ ((hP _).mpr ⟨i,z,hi,hz,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  rcases fac with ⟨hn,la⟩ | ⟨hn,rfl⟩
  · have eql := map_at L la
    rw [entry,ite_eq_left hn,eql,fy,(product_step_iff G hz (pair_domain L la).2).mp mul]
  · rw [entry,ite_eq_right hn,fy,(product_step_iff G hz G.unit_mem).mp mul]

private def Indexed (M : ZFCModel.{0}) (u i z : M.obj) : Prop :=
  ∃ w, w = M.ordered i z ∧ M.atPair u i w

private theorem dIndexed (M : ZFCModel.{0}) (u i z : Nat) :
    M.D (fun s => Indexed M (s u) (s i) (s z)) := by
  unfold Indexed
  sets16410

private theorem indexed_iff (u i z : M.obj) :
    Indexed M u i z ↔ M.atPair u i (M.ordered i z) :=
  ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

/-- An internal graph for every prefix product at the original internal finite length. -/
structure WordScan (G : GroupCode M) (l n p : M.obj) : Prop where
  map : M.Map p (M.succ n) G.carrier
  start : M.app p M.empty = G.id
  step : ∀ i, M.mem i n → M.app p (M.succ i) = G.prod (M.app p i) (M.app l i)

private theorem omega_down {i n : M.obj} (hn : M.mem n M.omega) (hi : M.mem i n) :
    M.mem i M.omega := M.omega_ord.1 _ hn _ hi

private theorem zero_in_prefix {n : M.obj} (hn : M.mem n M.omega) :
    M.mem M.empty (M.succ n) := by
  have h := M.laws.infinity.1.1
  rcases M.omega_ord.2.2 _ _ h hn with eq|h|h
  · exact (M.mem_succ _ _).mpr (.inr eq)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · exact (M.laws.empty_spec _ h).elim

private theorem succ_in_prefix {i n : M.obj} (hn : M.mem n M.omega) (hi : M.mem i n) :
    M.mem (M.succ i) (M.succ n) := by
  have hw := M.laws.infinity.1.2 i (omega_down hn hi)
  rcases M.omega_ord.2.2 _ _ hw hn with eq|h|h
  · exact (M.mem_succ _ _).mpr (.inr eq)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · rcases (M.mem_succ _ _).mp h with ii|eq
    · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hi _ ii)).elim
    · exact (not_self M _ (eq ▸ hi)).elim

theorem word_scan_exists (G : GroupCode M) {l n : M.obj} (hn : M.mem n M.omega)
    (L : M.Map l n G.carrier) : ∃ p, WordScan G l n p := by
  classical
  obtain ⟨P,hP⟩ := M.cartesian M.omega G.carrier
  obtain ⟨f,hf,step⟩ := word_transition G L hP
  let init := M.ordered M.empty G.id
  have initP : M.mem init P := (hP init).mpr ⟨_,_,M.laws.infinity.1.1,G.unit_mem,rfl⟩
  obtain ⟨u,hu,run⟩ := M.iterate hf initP
  have zer : Indexed M u M.empty G.id := (indexed_iff _ _ _).mpr run.1
  have nxt (i z) (hi : M.mem i M.omega) (hz : M.mem z G.carrier) (h : Indexed M u i z) :
      Indexed M u (M.succ i) (G.prod z (entry G l n i)) := by
    have hp := (hP (M.ordered i z)).mpr ⟨i,z,hi,hz,rfl⟩
    exact (indexed_iff _ _ _).mpr (step i z hi hz ▸
      run.2 _ _ _ _ ((indexed_iff _ _ _).mp h) (hf.2 _ hp).2 rfl)
  have all (i) (hi : M.mem i M.omega) : ∃ z, M.mem z G.carrier ∧ Indexed M u i z := by
    refine M.induct (push G.carrier (M.env u))
      (fun s => ∃ z, M.mem z (s 1) ∧ Indexed M (s 2) (s 0) z)
      (D.some ((D.atom M 0 2).both (dIndexed M 3 1 0))) ⟨G.id,G.unit_mem,zer⟩ ?_ i hi
    rintro j hj ⟨z,hz,h⟩
    refine ⟨_,product_mem G hz ?_,nxt j z hj hz h⟩
    by_cases d : M.mem j n
    · simpa only [entry,ite_eq_left d] using (L.2 j d).1
    · simpa only [entry,ite_eq_right d] using G.unit_mem
  obtain ⟨r,hr⟩ := M.relate (M.succ n) G.carrier (M.env u)
    (fun s => Indexed M (s 2) (s 0) (s 1)) (dIndexed M 5 0 1)
  have unq {i z w} (p : Indexed M u i z) (q : Indexed M u i w) : z = w :=
    (ordered_inj ((map_at hu ((indexed_iff _ _ _).mp p)).symm.trans
      (map_at hu ((indexed_iff _ _ _).mp q)))).2
  obtain ⟨p,hp,read⟩ := select hr (fun i hi => all i (omega_down (M.laws.infinity.1.2 n hn) hi))
  refine ⟨p,hp,unq (read _ (zero_in_prefix hn)) zer,?_⟩
  intro i hi
  have ii := (M.mem_succ n i).mpr (.inl hi)
  have rr := nxt i _ (omega_down hn hi) (hp.2 _ ii).1 (read _ ii)
  rw [entry,ite_eq_left hi] at rr
  exact unq (read _ (succ_in_prefix hn hi)) rr

private def EqualPrefix (M : ZFCModel.{0}) (p q i : M.obj) : Prop :=
  ∀ x y, M.atPair p i x → M.atPair q i y → x = y

private theorem dEqualPrefix (M : ZFCModel.{0}) (p q i : Nat) :
    M.D (fun s => EqualPrefix M (s p) (s q) (s i)) := by unfold EqualPrefix; sets16410

/-- Actual prefix equality of products for two finite words on a common
initial interval. Proof uses induction on the model's own omega. -/
theorem scan_agree (G : GroupCode M) {l m n k p q : M.obj}
    (hn : M.mem n M.omega) (hk : M.mem k M.omega)
    (P : WordScan G l n p) (Q : WordScan G m k q)
    (same : ∀ i, M.mem i n → M.mem i k → M.app l i = M.app m i) :
    ∀ i, M.mem i (M.succ n) → M.mem i (M.succ k) → M.app p i = M.app q i := by
  have all : ∀ i, M.mem i M.omega → EqualPrefix M p q i := by
    refine M.induct (push p (M.env q)) (fun s => EqualPrefix M (s 1) (s 2) (s 0))
      (dEqualPrefix M 1 2 0) ?_ ?_
    · intro x y hx hy
      exact (map_at P.map hx).symm.trans (P.start.trans (Q.start.symm.trans (map_at Q.map hy)))
    · intro i hi step x y hx hy
      change M.atPair p (M.succ i) x at hx
      change M.atPair q (M.succ i) y at hy
      have ip := (pair_domain P.map hx).1
      have iq := (pair_domain Q.map hy).1
      have lower {a : M.obj} (ha : M.mem a M.omega) (h : M.mem (M.succ i) (M.succ a)) :
          M.mem i a := by
        rcases (M.mem_succ _ _).mp h with h|rfl
        · exact M.omega_ord.2.1 _ ha _ h _ ((M.mem_succ i i).mpr (.inr rfl))
        · exact (M.mem_succ i i).mpr (.inr rfl)
      have il := lower hn ip
      have ir := lower hk iq
      have eq := step _ _ (P.map.2 _ ((M.mem_succ n i).mpr (.inl il))).2
        (Q.map.2 _ ((M.mem_succ k i).mpr (.inl ir))).2
      rw [← map_at P.map hx,← map_at Q.map hy,P.step i il,Q.step i ir,eq,same i il ir]
  intro i hp hq
  exact all i (omega_down (M.laws.infinity.1.2 n hn) hp) _ _ (P.map.2 i hp).2
    (Q.map.2 i hq).2

/-- A finite product tested using only an actual internal scan and an
actual final value. This is a predicate on the three original objects. -/
def WordValue (G : GroupCode M) (l n z : M.obj) : Prop :=
  ∃ p, WordScan G l n p ∧ M.atPair p n z

private def ScanCode (M : ZFCModel.{0}) (A mul e l n p s : M.obj) : Prop :=
  s = M.succ n ∧ M.Map p s A ∧ M.atPair p M.empty e ∧
  ∀ i j x y z, M.mem i n → j = M.succ i →
    M.atPair p i x → M.atPair l i y → M.atPair p j z → ProductStep M mul x y z

/-- Definability takes the actual ground empty set as an explicit parameter
in the decoding environment. -/
private def ScanCodeAt (M : ZFCModel.{0}) (A mul e o l n p s : M.obj) : Prop :=
  s = M.succ n ∧ M.Map p s A ∧ M.atPair p o e ∧
  ∀ i j x y z, M.mem i n → j = M.succ i →
    M.atPair p i x → M.atPair l i y → M.atPair p j z → ProductStep M mul x y z

private theorem dScanCodeAt (M : ZFCModel.{0}) (A mul e o l n p s : Nat) :
    M.D (fun E => ScanCodeAt M (E A) (E mul) (E e) (E o) (E l) (E n) (E p) (E s)) := by
  unfold ScanCodeAt
  repeat first | apply dProductStep | apply D.graph | apply D.atPair | apply D.both |
    apply D.atom | apply D.every | apply D.imp | apply D.succEq

private theorem scan_code_iff (G : GroupCode M) {l n p : M.obj}
    (hn : M.mem n M.omega) (L : M.Map l n G.carrier) :
    ScanCode M G.carrier G.mul G.id l n p (M.succ n) ↔ WordScan G l n p := by
  constructor
  · rintro ⟨_,hp,hz,h⟩
    refine ⟨hp,map_at hp hz,?_⟩
    intro i hi
    have ip := (M.mem_succ n i).mpr (.inl hi)
    have is := succ_in_prefix hn hi
    exact ((product_step_iff G (hp.2 i ip).1 (L.2 i hi).1).mp
      (h i (M.succ i) _ _ _ hi rfl (hp.2 i ip).2 (L.2 i hi).2 (hp.2 _ is).2)).symm
  · intro h
    refine ⟨rfl,h.map,h.start ▸ (h.map.2 _ (zero_in_prefix hn)).2,?_⟩
    rintro i _ x y z hi rfl hx hy hz
    have xp := map_at h.map hx
    have yl := map_at L hy
    have zp := map_at h.map hz
    subst x y z
    exact (product_step_iff G (pair_domain h.map hx).2 (pair_domain L hy).2).mpr (h.step i hi).symm

/-- A single first-order membership formula, not an external relation on
metatheoretic finite lists. -/
def RawWordValue (M : ZFCModel.{0}) (A mul e o l n z : M.obj) : Prop :=
  ∃ p s, ScanCodeAt M A mul e o l n p s ∧ M.atPair p n z

theorem dRawWordValue (M : ZFCModel.{0}) (A mul e o l n z : Nat) :
    M.D (fun E => RawWordValue M (E A) (E mul) (E e) (E o) (E l) (E n) (E z)) := by
  unfold RawWordValue
  apply D.some
  apply D.some
  exact (dScanCodeAt M (A+2) (mul+2) (e+2) (o+2) (l+2) (n+2) 1 0).both
    (D.atPair M 1 (n+2) (z+2))

theorem raw_word_value (G : GroupCode M) {l n z : M.obj} (hn : M.mem n M.omega)
    (L : M.Map l n G.carrier) :
    RawWordValue M G.carrier G.mul G.id M.empty l n z ↔ WordValue G l n z := by
  constructor
  · rintro ⟨p,s,h,v⟩
    have e : s = M.succ n := h.1
    subst s
    exact ⟨p,(scan_code_iff G hn L).mp h,v⟩
  · rintro ⟨p,h,v⟩
    exact ⟨p,_,(scan_code_iff G hn L).mpr h,v⟩

theorem word_value_unique (G : GroupCode M) {l n : M.obj} (hn : M.mem n M.omega)
    (L : M.Map l n G.carrier) :
    ∃ z, WordValue G l n z ∧ ∀ y, WordValue G l n y → y = z := by
  obtain ⟨p,hp⟩ := word_scan_exists G hn L
  have top : M.mem n (M.succ n) := (M.mem_succ n n).mpr (.inr rfl)
  refine ⟨M.app p n,⟨p,hp,(hp.map.2 n top).2⟩,?_⟩
  rintro z ⟨q,hq,h⟩
  exact (map_at hq.map h).symm.trans (scan_agree G hn hn hq hp (fun _ _ _ => rfl) _ top top)

end IU16410.SINMetric

#print axioms IU16410.SINMetric.word_scan_exists
#print axioms IU16410.SINMetric.scan_agree

#print axioms IU16410.SINMetric.dRawWordValue
#print axioms IU16410.SINMetric.raw_word_value
#print axioms IU16410.SINMetric.word_value_unique
