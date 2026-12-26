import IU322ThinningAdapter
import IU823LogicFO

/-! Fixed arity inside an arbitrary membership model. -/
open IU823FO IU16410 Set Function
open scoped Classical
noncomputable section
namespace IU322.Internal
universe u
variable (M : Model.{u})

theorem pair_eq_iff (x y z t : M.obj) :
    M.pair x y = M.pair z t ↔ (x = z ∧ y = t) ∨ (x = t ∧ y = z) := by
  rw [← Set.pair_eq_pair_iff]
  constructor
  · intro h
    ext w
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,← M.pair_spec] using
      (show M.mem w (M.pair x y) ↔ M.mem w (M.pair z t) from by rw [h])
  · intro h
    apply M.ext
    intro w
    rw [M.pair_spec,M.pair_spec]
    exact Set.ext_iff.mp h w

theorem ord_iff (a b c d : M.obj) :
    M.ordered a b = M.ordered c d ↔ a = c ∧ b = d := by
  simp only [Sets.ordered,Sets.singleton,pair_eq_iff]
  grind

theorem zero_ne : M.empty ≠ M.singleton M.empty := by
  intro h
  have h1 : M.mem M.empty (M.singleton M.empty) := (M.pair_spec _ _ _).mpr (.inl rfl)
  rw [← h] at h1
  exact M.empty_spec _ h1

theorem rootV : V (base M) (fun x => x) := V.var (.inl rfl)

/-- Exact graph of a set function. No assumption about the unconstrained
Skolem field app of the underlying membership language is needed. -/
def On (g a : M.obj) (f : M.obj → M.obj) : Prop :=
  ∀ t, M.mem t g ↔ ∃ x, M.mem x a ∧ t = M.ordered x (f x)

theorem graph_read {g a : M.obj} {f : M.obj → M.obj} (h : On M g a f)
    {x : M.obj} (hx : M.mem x a) : read M g x = f x := by
  apply pick_spec (p:=M.atPair g x) ((h _).mpr ⟨_,hx,rfl⟩)
  intro y hy
  obtain ⟨w,_,eq⟩ := (h _).mp hy
  obtain ⟨rfl,h'⟩ := (ord_iff M _ _ _ _).mp eq
  exact h'

theorem graph_exists (a : M.obj) {f : M.obj → M.obj} (v : V (base M) f) :
    ∃ g, On M g a f := IU823FO.replace a ((rootV M).ord v)

def Small (a : M.obj) : Prop :=
  M.sub a (M.power M.omega) ∧ ∃ g : M.obj, On M g a (read M g) ∧
    (∀ x, M.mem x a → M.mem (read M g x) M.omega) ∧
    ∀ x y, M.mem x a → M.mem y a → read M g x = read M g y → x = y

def Large (a : M.obj) : Prop :=
  M.sub a (M.power M.omega) ∧ ∃ g : M.obj, On M g a (read M g) ∧
    (∀ x, M.mem x a → M.mem (read M g x) M.omega) ∧
    (∀ x y, M.mem x a → M.mem y a → read M g x = read M g y → x = y) ∧
    ∀ n, M.mem n M.omega → ∃ x, M.mem x a ∧ read M g x = n

theorem pair_space (A : M.obj) :
    ∃ B, ∀ p, M.mem p B ↔ ∃ a b, M.mem a A ∧ M.mem b A ∧ a ≠ b ∧ p = M.pair a b := by
  have H : IU823FO.D (base M) (fun p => ∃ a b, a ≠ b ∧ p = M.pair a b) := by
    apply IU823FO.D.ex
    apply IU823FO.D.ex
    exact (((V.last _).up.eq (V.last _)).neg).and
      ((rootV M).up.up.eq ((V.last _).up.pair (V.last _)))
  obtain ⟨B,h⟩ := sep (M.power A) H
  refine ⟨B,fun p => (h p).trans ?_⟩
  rw [M.power_spec]
  constructor
  · rintro ⟨hp,a,b,ne,rfl⟩
    exact ⟨a,b,hp _ ((M.pair_spec _ _ _).mpr (.inl rfl)),
      hp _ ((M.pair_spec _ _ _).mpr (.inr rfl)),ne,rfl⟩
  · rintro ⟨a,b,ha,hb,ne,rfl⟩
    refine ⟨fun z hz => ?_,a,b,ne,rfl⟩
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;> assumption

def pairs (A : M.obj) := (pair_space M A).choose

theorem mem_pairs (A p : M.obj) : M.mem p (pairs M A) ↔
    ∃ a b, M.mem a A ∧ M.mem b A ∧ a ≠ b ∧ p = M.pair a b :=
  (pair_space M A).choose_spec p

/-- Equality tests on all ordered pairs of inputs are internal sets,
even when the answer map has no definability properties. -/
theorem equality_graph (A g : M.obj) :
    ∃ E, ∀ p q, M.mem (M.ordered p q) E ↔
      M.mem p A ∧ M.mem q A ∧ read M g p = read M g q := by
  have H : IU823FO.D (base M) (fun t => ∃ p q, M.mem p A ∧ M.mem q A ∧
      read M g p = read M g q ∧ t = M.ordered p q) := by
    apply IU823FO.D.ex
    apply IU823FO.D.ex
    exact ((V.last _).up.mem (V.const A)).and (((V.last _).mem (V.const A)).and
      ((((V.const g).rd (V.last _).up).eq ((V.const g).rd (V.last _))).and
        ((rootV M).up.up.eq ((V.last _).up.ord (V.last _)))))
  obtain ⟨E,h⟩ := sep (M.power (M.power A)) H
  refine ⟨E,fun p q => (h _).trans ?_⟩
  constructor
  · rintro ⟨_,x,y,hx,hy,eq,e⟩
    obtain ⟨rfl,rfl⟩ := (ord_iff M _ _ _ _).mp e
    exact ⟨hx,hy,eq⟩
  · rintro ⟨hp,hq,eq⟩
    refine ⟨(M.power_spec _ _).mpr ?_,p,q,hp,hq,eq,rfl⟩
    intro z hz
    apply (M.power_spec _ _).mpr
    intro w hw
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;>
      rcases (M.pair_spec _ _ _).mp hw with rfl|rfl <;> assumption

def meet (p : M.obj) : M.obj :=
  pick M.empty fun a => ∀ z, M.mem z a ↔ M.mem z (M.sUnion p) ∧
    ∀ b, M.mem b p → M.mem z b

theorem meet_pair (x y w : M.obj) :
    M.mem w (meet M (M.pair x y)) ↔ M.mem w x ∧ M.mem w y := by
  obtain ⟨a,h⟩ := sep x ((rootV M).mem (V.const y))
  have spec (z) : M.mem z a ↔ M.mem z (M.sUnion (M.pair x y)) ∧
      ∀ b, M.mem b (M.pair x y) → M.mem z b := by
    rw [h,M.union_spec]
    simp only [M.pair_spec]
    grind
  have eq : meet M (M.pair x y) = a :=
    pick_spec spec (fun b hb => M.ext _ _ fun z => (hb z).trans (spec z).symm)
  rw [eq]
  exact h w

theorem join_pair (x y w : M.obj) :
    M.mem w (M.sUnion (M.pair x y)) ↔ M.mem w x ∨ M.mem w y := by
  rw [M.union_spec]
  simp only [M.pair_spec]
  grind

theorem meetV {Γ : Type u} {A : Ctx M Γ} {p : Γ → M.obj} (hp : V A p) :
    V A (fun a => meet M (p a)) := by
  apply V.pick (r:=fun a x => ∀ z, M.mem z x ↔ M.mem z (M.sUnion (p a)) ∧
    ∀ b, M.mem b (p a) → M.mem z b) (V.const _)
  apply IU823FO.D.all
  apply IU823FO.D.iff ((V.last _).mem (V.last _).up)
  apply IU823FO.D.and ((V.last _).mem hp.su.up.up)
  apply IU823FO.D.all
  exact ((V.last _).mem hp.up.up.up).imp ((V.last _).up.mem (V.last _))

def bitSet (b : Bool) := if b then M.singleton M.empty else M.empty

theorem bit_inj : Injective (bitSet M) := by
  intro a b
  cases a <;> cases b <;> simp [bitSet,zero_ne M,(zero_ne M).symm]

/-- Finite Kuratowski records. The first bit separates the branches.
The next two distinguish the constant, a selected set and the pair. -/
def record (b u v : Bool) (x : M.obj) :=
  M.ordered (bitSet M b) (M.ordered (bitSet M u) (M.ordered (bitSet M v) x))

theorem rec_iff (b u v c i j : Bool) (x y : M.obj) :
    record M b u v x = record M c i j y ↔ b = c ∧ u = i ∧ v = j ∧ x = y := by
  simp only [record,ord_iff,(bit_inj M).eq_iff]

def cRec (i : Fin 4) (a b p : M.obj) :=
  if i = 0 then record M false false false M.empty
  else if i = 1 then record M false false true a
  else if i = 2 then record M false false true b
  else record M false true false p

def sRec (b : Bool) (i : Fin 3) (a p : M.obj) :=
  if i = 0 then record M b false false M.empty
  else if i = 1 then record M b false true a
  else record M b true true p

def actual (r : Rule) (p : M.obj) :=
  if M.mem (meet M p) p then cRec M (cIndex r) (meet M p) (M.sUnion p) (M.ordered (meet M p) (M.sUnion p))
  else sRec M (separate r) (sIndex r) (meet M p) p

theorem recordV {Γ : Type u} {A : Ctx M Γ} {p : Γ → M.obj} (b i j : Bool)
    (hp : V A p) : V A (fun a => record M b i j (p a)) :=
  (V.const _).ord ((V.const _).ord ((V.const _).ord hp))

theorem actualV {Γ : Type u} {A : Ctx M Γ} {p : Γ → M.obj} (r : Rule) (hp : V A p) :
    V A (fun a => actual M r (p a)) := by
  unfold actual
  apply V.ite ((meetV M hp).mem hp)
  · unfold cRec
    split <;> [exact V.const _; skip]
    split <;> [exact recordV M _ _ _ (meetV M hp); skip]
    split <;> [exact recordV M _ _ _ hp.su; exact recordV M _ _ _ ((meetV M hp).ord hp.su)]
  · unfold sRec
    split <;> [exact V.const _; skip]
    split <;> [exact recordV M _ _ _ (meetV M hp); exact recordV M _ _ _ hp]

theorem all_graphs (A : M.obj) (r : Rule) :
    ∃ g, On M g (pairs M A) (actual M r) ∧
      (∀ p, M.mem p (pairs M A) → read M g p = actual M r p) ∧
      ∃ E, ∀ p q, M.mem (M.ordered p q) E ↔ M.mem p (pairs M A) ∧
        M.mem q (pairs M A) ∧ actual M r p = actual M r q := by
  obtain ⟨g,h⟩ := graph_exists M (pairs M A) (actualV M r (rootV M))
  obtain ⟨E,e⟩ := equality_graph M (pairs M A) g
  exact ⟨g,h,fun _ => graph_read M h,E,fun p q => (e p q).trans
    (and_congr_right fun hp => and_congr_right fun hq => by
      rw [graph_read M h hp,graph_read M h hq])⟩

/-- Closed columns, on a fixed standard finite set of coordinates.
The quantifier over w ranges over the model, including nonstandard reals. -/
def closed {ι : Type} (t : ι → M.obj) : Set (Set ι) :=
  {a | ∀ u : Set (Set ι), ∅ ∈ u → Set.univ ∈ u →
    (∀ i j, i ∈ u → j ∈ u → i ∩ j ∈ u) →
    (∀ w, {i | M.mem w (t i)} ∈ u) → a ∈ u}

variable {ι κ : Type}

theorem closed_pull (t : ι → M.obj) (π : κ → ι) :
    closed M (t ∘ π) = (Set.preimage π) '' closed M t := by
  ext a
  constructor
  · intro h
    apply h
    · exact ⟨∅,fun _ z _ _ _ => z,rfl⟩
    · exact ⟨univ,fun _ _ z _ _ => z,rfl⟩
    · rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
      exact ⟨i ∩ j,fun u z o m c => m _ _ (hi u z o m c) (hj u z o m c),rfl⟩
    · exact fun w => ⟨_,fun _ _ _ _ c => c w,rfl⟩
  · rintro ⟨b,hb,rfl⟩ u z o m c
    exact hb {b | π ⁻¹' b ∈ u} z o (fun _ _ hi hj => m _ _ hi hj) c

def inter (a b : M.obj) := meet M (M.pair a b)

theorem meet_test (t : ι → M.obj) (a b c d : ι) :
    inter M (t a) (t b) = inter M (t c) (t d) ↔
      ∀ U ∈ closed M t, (a ∈ U ∧ b ∈ U ↔ c ∈ U ∧ d ∈ U) := by
  constructor
  · intro e U h
    apply h {V | a ∈ V ∧ b ∈ V ↔ c ∈ V ∧ d ∈ V}
    · simp
    · simp
    · intro i j hi hj
      simp only [mem_ofPred_eq,mem_inter_iff] at *
      tauto
    · intro w
      simp only [mem_ofPred_eq,← meet_pair]
      exact iff_of_eq (congrArg (M.mem w) e)
  · intro h
    apply M.ext
    intro w
    rw [inter,inter,meet_pair,meet_pair]
    exact h _ (fun _ _ _ _ c => c w)

theorem ce_test (s : ι → IU321.Xh) (a b c d : ι) :
    (s a).1 ∩ (s b).1 = (s c).1 ∩ (s d).1 ↔
      ∀ U ∈ IU321.shape s, (a ∈ U ∧ b ∈ U ↔ c ∈ U ∧ d ∈ U) := by
  rw [← shape_bridge]
  constructor
  · intro e U h
    apply h {V | a ∈ V ∧ b ∈ V ↔ c ∈ V ∧ d ∈ V}
    · simp
    · simp
    · intro i j hi hj
      simp only [mem_ofPred_eq,mem_inter_iff] at *
      tauto
    · exact Set.ext_iff.mp e
  · exact fun h => Set.ext fun w => h (IU321.column s w)
      (by rw [shape_bridge]; exact IU321.column_mem s w)

theorem inter_self (x : M.obj) : inter M x x = x :=
  M.ext _ _ fun w => (meet_pair M x x w).trans ⟨And.left,fun h => ⟨h,h⟩⟩

theorem ix {t : ι → M.obj} {s : ι → IU321.Xh} (h : closed M t = IU321.shape s)
    (a b c d : ι) : inter M (t a) (t b) = inter M (t c) (t d) ↔
    (s a).1 ∩ (s b).1 = (s c).1 ∩ (s d).1 := by rw [meet_test,ce_test,h]

theorem rows {t : ι → M.obj} {s : ι → IU321.Xh} (h : closed M t = IU321.shape s)
    (a b : ι) : t a = t b ↔ (s a).1 = (s b).1 := by
  simpa only [inter_self, Set.inter_self] using ix M h a a b b

theorem le_rows {t : ι → M.obj} {s : ι → IU321.Xh} (h : closed M t = IU321.shape s)
    (a b : ι) : M.sub (t a) (t b) ↔ (s a).1 ⊆ (s b).1 := by
  have eq : M.sub (t a) (t b) ↔ inter M (t a) (t b) = t a := by
    constructor
    · exact fun l => M.ext _ _ fun w =>
        (meet_pair M _ _ _).trans ⟨And.left,fun k => ⟨k,l w k⟩⟩
    · intro e w hw
      exact ((meet_pair M _ _ w).mp (show M.mem w (inter M (t a) (t b)) from e.symm ▸ hw)).2
  rw [eq,← Set.inter_eq_left]
  simpa only [inter_self, Set.inter_self] using ix M h a b a a

theorem actual_eq (r : Rule) (x y : M.obj) :
    actual M r (M.pair x y) =
      if M.sub x y then cRec M (cIndex r) x y (M.ordered x y)
      else if M.sub y x then cRec M (cIndex r) y x (M.ordered y x)
      else sRec M (separate r) (sIndex r) (inter M x y) (M.pair x y) := by
  have l (a b : M.obj) (e : M.sub a b) : actual M r (M.pair a b) =
      cRec M (cIndex r) a b (M.ordered a b) := by
    have h : meet M (M.pair a b) = a :=
      M.ext _ _ fun w => (meet_pair M _ _ _).trans ⟨And.left,fun k => ⟨k,e w k⟩⟩
    have k : M.sUnion (M.pair a b) = b :=
      M.ext _ _ fun w => (join_pair M _ _ _).trans ⟨fun v => v.elim (e w) id,Or.inr⟩
    simp [actual,h,k,M.pair_spec]
  split
  · exact l _ _ ‹_›
  next h =>
    split
    · rw [(pair_eq_iff M x y y x).mpr (.inr ⟨rfl,rfl⟩)]
      exact l _ _ ‹_›
    next k =>
      have n : ¬ M.mem (meet M (M.pair x y)) (M.pair x y) := by
        intro w
        rcases (M.pair_spec _ _ _).mp w with a|a
        · exact h fun z hz => ((meet_pair M x y z).mp (by rw [a]; exact hz)).2
        · exact k fun z hz => ((meet_pair M x y z).mp (by rw [a]; exact hz)).1
      exact ite_eq_right n

abbrev J := Fin 2 ⊕ Fin 2
abbrev Vec (M : Model.{u}) := Fin 2 → M.obj

def upair (x : Vec M) := M.pair (x 0) (x 1)
def joint (x y : Vec M) : J → M.obj := Sum.elim x y

set_option maxHeartbeats 1100000
/-- Exact comparison, including each of the three permitted mergers.
There is no enumeration of the model's reals in this transport. -/
theorem compare_keys (r : Rule) {x y : Vec M} {p q : P}
    (h : closed M (joint M x y) = IU321.shape (IU321.joint p q)) :
    actual M r (upair M x) = actual M r (upair M y) ↔ key r p = key r q := by
  let t := joint M x y
  let s := IU321.joint p q
  let c (i j : J) := cRec M (cIndex r) (t i) (t j) (M.ordered (t i) (t j))
  let d (i j : J) := sRec M (separate r) (sIndex r) (inter M (t i) (t j)) (M.pair (t i) (t j))
  let a (i j : J) := (false,cData (cIndex r) (s i).1 (s j).1)
  let b (i j : J) := (separate r,sData (sIndex r) (s i).1 (s j).1)
  have eq (i j : J) : t i = t j ↔ (s i).1 = (s j).1 := rows M h _ _
  have eqm (i j k l : J) : inter M (t i) (t j) = inter M (t k) (t l) ↔
      (s i).1 ∩ (s j).1 = (s k).1 ∩ (s l).1 := ix M h _ _ _ _
  have cross (i j k : J) : t i = inter M (t j) (t k) ↔ (s i).1 = (s j).1 ∩ (s k).1 := by
    simpa only [inter_self, Set.inter_self] using eqm i i j k
  have cc (i j k l : J) : c i j = c k l ↔ a i j = a k l := by
    unfold c a cRec cData
    split_ifs <;> simp [rec_iff,ord_iff,eq]
  have ss (i j k l : J) : d i j = d k l ↔ b i j = b k l := by
    unfold d b sRec sData
    split_ifs <;> simp [rec_iff,pair_eq_iff,Set.pair_eq_pair_iff,eq,eqm]
  have cs (i j k l : J) : c i j = d k l ↔ a i j = b k l := by
    unfold c a d b cRec cData sRec sData
    split_ifs <;> simp [rec_iff,cross]
  have sc (i j k l : J) : d i j = c k l ↔ b i j = a k l :=
    eq_comm.trans ((cs k l i j).trans eq_comm)
  let f (i j : J) := if M.sub (t i) (t j) then c i j else
    if M.sub (t j) (t i) then c j i else d i j
  let g (i j : J) := if (s i).1 ⊆ (s j).1 then a i j else
    if (s j).1 ⊆ (s i).1 then a j i else b i j
  have l (i j : J) : M.sub (t i) (t j) ↔ (s i).1 ⊆ (s j).1 := le_rows M h _ _
  rw [upair,upair,actual_eq,actual_eq]
  change f (.inl 0) (.inl 1) = f (.inr 0) (.inr 1) ↔ g (.inl 0) (.inl 1) = g (.inr 0) (.inr 1)
  simp only [f,g,l]
  split_ifs <;> simp only [cc,cs,sc,ss]

/-- On the two coordinates an oriented chain has exactly the printed
three columns. The other shape has all four columns. -/
theorem two_shapes (x : Vec M) (ne : x 0 ≠ x 1) (h : ¬ M.sub (x 1) (x 0)) :
    (M.sub (x 0) (x 1) → closed M x = line.cols) ∧
    (¬ M.sub (x 0) (x 1) → closed M x = box.cols) := by
  have atom (i j : Fin 2) (ij : i ≠ j) (k : ¬ M.sub (x i) (x j)) :
      {i} ∈ closed M x := by
    unfold Sets.sub at k
    push Not at k
    obtain ⟨w,hi,hj⟩ := k
    have e : ({i} : Set (Fin 2)) = {a | M.mem w (x a)} := by
      ext a
      rcases (show a = i ∨ a = j by omega) with rfl|rfl <;> simp [hi,hj,ij.symm]
    rw [e]
    exact fun _ _ _ _ hc => hc w
  have e := atom 1 0 (by decide) h
  have z : ∅ ∈ closed M x := fun _ b _ _ _ => b
  have o : univ ∈ closed M x := fun _ _ b _ _ => b
  have diff : ¬ M.sub (x 1) (x 0) ∨ ¬ M.sub (x 0) (x 1) := by
    by_contra! hc
    exact ne (M.ext _ _ fun w => ⟨hc.2 w,hc.1 w⟩)
  constructor
  · intro l
    refine Subset.antisymm (fun _ k => k _ line.bot_mem line.top_mem
      (fun _ _ => line.meet_mem) (fun w => l w)) ?_
    intro a ha
    rcases four a with rfl|rfl|rfl|rfl
    · exact z
    · exact False.elim ((show (1 : Fin 2) ≠ 0 by decide) (ha rfl))
    · exact e
    · exact o
  · intro k
    refine Subset.antisymm (subset_univ _) ?_
    intro a _
    rcases four a with rfl|rfl|rfl|rfl
    · exact z
    · exact atom 0 1 (by decide) k
    · exact e
    · exact o

/-- Standard finite von Neumann ordinals, used solely for finite tables. -/
def num : ℕ → M.obj := Nat.rec M.empty (fun _ x => M.succ x)

theorem succ_mem (a w : M.obj) : M.mem w (M.succ a) ↔ M.mem w a ∨ w = a := by
  rw [Sets.succ,join_pair,Sets.singleton,M.pair_spec,or_self]

theorem num_mem (n : ℕ) : M.mem (num M n) M.omega := by
  induction n with
  | zero => exact M.infinity.1.1
  | succ n h => exact M.infinity.1.2 _ h

theorem num_sub (n : ℕ) : M.sub (num M n) M.omega := by
  induction n with
  | zero => exact fun w h => (M.empty_spec w h).elim
  | succ n h =>
    intro w hw
    rcases (succ_mem M _ _).mp hw with k|rfl
    · exact h w k
    · exact num_mem M _

theorem num_inj : Injective (num M) := by
  have lt (n k : ℕ) (h : n < k) : M.mem (num M n) (num M k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      change M.mem (num M n) (M.succ (num M k))
      rw [succ_mem]
      rcases (show n < k ∨ n = k by omega) with l|rfl
      · exact .inl (ih l)
      · exact .inr rfl
  have ir (x : M.obj) : ¬ M.mem x x := by
    intro h
    have m : M.mem x (M.singleton x) := (M.pair_spec _ _ _).mpr (.inl rfl)
    obtain ⟨a,ha,e⟩ := M.foundation (M.singleton x) (fun eq => M.empty_spec _ (eq ▸ m))
    have ax : a = x := ((M.pair_spec _ _ _).mp ha).elim id id
    exact e x (ax.symm ▸ h : M.mem x a) m
  intro n k eq
  rcases lt_trichotomy n k with h|h|h
  · exact (ir _ (eq ▸ lt n k h : M.mem (num M k) (num M k))).elim
  · exact h
  · exact (ir _ (eq ▸ lt k n h : M.mem (num M k) (num M k))).elim

theorem finite_set (s : Set M.obj) (hs : s.Finite) :
    ∃ a, ∀ w, M.mem w a ↔ w ∈ s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨M.empty,fun w => iff_of_false (M.empty_spec w) (notMem_empty _)⟩
  | @insert a s _ _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨M.sUnion (M.pair (M.singleton a) b),fun w => by
      rw [join_pair,Sets.singleton,M.pair_spec,or_self,hb,mem_insert_iff]⟩

theorem nums_small (a : M.obj) (h : ∀ w, M.mem w a → ∃ n, w = num M n) : Small M a := by
  obtain ⟨g,hg⟩ := graph_exists M a (rootV M)
  have e (x) (hx : M.mem x a) : read M g x = x := graph_read M hg hx
  refine ⟨?_,g,?_,?_,fun x y hx hy k => (e _ hx).symm.trans (k.trans (e _ hy))⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := h _ hx
    exact (M.power_spec _ _).mpr (num_sub M n)
  · intro t
    exact (hg t).trans (exists_congr fun x => and_congr_right fun hx => by rw [e x hx])
  · intro x hx
    rw [e x hx]
    obtain ⟨n,rfl⟩ := h _ hx
    exact num_mem M n

/-- All columns of a finite code table are the desired columns, with
possibly additional empty columns. -/
theorem columns {R : Type*} {S : Set (Set ι)} (z : ∅ ∈ S)
    (code : Set ι → R) (inj : Injective code) (f : R → Set ι)
    (h : ∀ w i, i ∈ f w ↔ ∃ U ∈ S, w = code U ∧ i ∈ U) :
    range f = S := by
  ext U
  constructor
  · rintro ⟨w,rfl⟩
    by_cases k : ∃ V ∈ S, w = code V
    · obtain ⟨V,hV,rfl⟩ := k
      have eq : f (code V) = V := by
        ext i
        simp [h,inj.eq_iff,hV]
      rwa [eq]
    · have e : f w = ∅ := eq_empty_of_forall_notMem fun i hi => by
        obtain ⟨V,hV,a,_⟩ := (h _ _).mp hi
        exact k ⟨V,hV,a⟩
      rwa [e]
  · intro hu
    exact ⟨code U,by ext i; simp [h,inj.eq_iff,hu]⟩

/-- Realize the full column family in finite, genuinely internal small
sets. The arity can include several pairs with shared entries. -/
theorem encode [Finite ι] (s : ι → IU321.Xh) :
    ∃ t : ι → M.obj, (∀ i, Small M (t i)) ∧ closed M t = IU321.shape s := by
  obtain ⟨f,inj⟩ := Countable.exists_injective_nat (Set ι)
  let code := num M ∘ f
  let S := IU321.shape s
  let rows' (i : ι) := code '' {U ∈ S | i ∈ U}
  choose t ht using fun i => finite_set M (rows' i) ((Set.toFinite _).image _)
  have spec (w : M.obj) (i : ι) : M.mem w (t i) ↔ ∃ U ∈ S, w = code U ∧ i ∈ U := by
    rw [ht]
    simp only [rows',mem_image,mem_ofPred_eq]
    grind
  have cols := columns (IU321.bottom_mem s) code ((num_inj M).comp inj)
    (fun w => {i | M.mem w (t i)}) spec
  refine ⟨t,fun i => nums_small M _ (fun w hw => ?_),Subset.antisymm ?_ ?_⟩
  · obtain ⟨U,_,e,_⟩ := (spec _ _).mp hw
    exact ⟨f U,e⟩
  · exact fun _ h => h _ (IU321.bottom_mem s) (IU321.top_mem s)
      (fun _ _ => IU321.inter_mem) (fun w => cols ▸ mem_range_self w)
  · intro U hu
    obtain ⟨w,h⟩ := (Set.ext_iff.mp cols U).mpr hu
    rw [← h]
    exact fun _ _ _ _ c => c w

theorem decode [Finite ι] (t : ι → M.obj) :
    ∃ s : ι → IU321.Xh, closed M t = IU321.shape s := by
  obtain ⟨f,inj⟩ := Countable.exists_injective_nat (Set ι)
  let code : Set ι → CE.C := fun U n => decide (f U = n)
  have ic : Injective code := by
    intro U V h
    apply inj
    simpa [code] using congrFun h (f V)
  let S := closed M t
  let s : ι → IU321.Xh := fun i =>
    ⟨code '' {U ∈ S | i ∈ U},((Set.toFinite _).image _).countable⟩
  have cols := columns (show ∅ ∈ S from fun _ z _ _ _ => z) code ic
    (fun w => {i | w ∈ (s i).1}) (by
      intro w i
      simp only [s,mem_image,mem_ofPred_eq]
      grind)
  refine ⟨s,?_⟩
  rw [← shape_bridge]
  apply Subset.antisymm
  · intro U hu
    obtain ⟨w,h⟩ := (Set.ext_iff.mp cols U).mpr hu
    rw [← h]
    exact fun _ _ _ _ c => c w
  · intro U hu
    apply hu S (fun _ z _ _ _ => z) (fun _ _ o _ _ => o)
    · exact fun _ _ a b u z o m c => m _ _ (a u z o m c) (b u z o m c)
    · intro w
      exact (Set.ext_iff.mp cols _).mp ⟨w,rfl⟩

def Legal (x : Vec M) := (∀ i, Small M (x i)) ∧ x 0 ≠ x 1

theorem legal_of_rep {x : Vec M} {p : P} (k : ∀ i, Small M (x i))
    (h : closed M x = IU321.shape p) : Legal M x :=
  ⟨k,fun e => (by decide : (0 : Fin 2) ≠ 1)
    (p.injective (Subtype.ext ((rows M h 0 1).mp e)))⟩

theorem pull {t : ι → M.obj} {s : ι → IU321.Xh}
    (h : closed M t = IU321.shape s) (π : κ → ι) :
    closed M (t ∘ π) = IU321.shape (s ∘ π) := by
  rw [closed_pull,IU321.shape_pullback,h]

theorem encode_family [Finite ι] (p : ι → P) :
    ∃ x : ι → Vec M, (∀ i, Legal M (x i)) ∧
    ∀ i j, closed M (joint M (x i) (x j)) = IU321.shape (IU321.joint (p i) (p j)) := by
  obtain ⟨t,k,h⟩ := encode M (fun z : ι × Fin 2 => p z.1 z.2)
  refine ⟨fun i a => t (i,a),fun i => legal_of_rep M (p:=p i) (fun a => k (i,a))
    (pull M h (Prod.mk i)),fun i j => ?_⟩
  let π : J → ι × Fin 2 := Sum.elim (Prod.mk i) (Prod.mk j)
  have a : joint M (fun z => t (i,z)) (fun z => t (j,z)) = t ∘ π :=
    funext fun z => by cases z <;> rfl
  have b : IU321.joint (p i) (p j) = (fun z : ι × Fin 2 => p z.1 z.2) ∘ π :=
    funext fun z => by cases z <;> rfl
  rw [a,b]
  exact pull M h π

theorem encode_pair (p q : P) : ∃ x y, Legal M x ∧ Legal M y ∧
    closed M (joint M x y) = IU321.shape (IU321.joint p q) := by
  obtain ⟨x,k,h⟩ := encode_family M (fun b : Bool => if b then p else q)
  exact ⟨_,_,k true,k false,h true false⟩

theorem decode_pair {x y : Vec M} (hx : x 0 ≠ x 1) (hy : y 0 ≠ y 1) :
    ∃ p q : P, closed M (joint M x y) = IU321.shape (IU321.joint p q) := by
  obtain ⟨s,h⟩ := decode M (joint M x y)
  have inj (z : Vec M) (k : z 0 ≠ z 1) (π : Fin 2 → J) (e : joint M x y ∘ π = z) :
      Injective (s ∘ π) := by
    intro i j eq
    have eq' : z i = z j := e ▸ ((rows M (pull M h π) i j).mpr (congrArg Subtype.val eq))
    fin_cases i <;> fin_cases j
    · rfl
    · exact (k eq').elim
    · exact (k eq'.symm).elim
    · rfl
  refine ⟨⟨_,inj x hx Sum.inl rfl⟩,⟨_,inj y hy Sum.inr rfl⟩,h.trans ?_⟩
  exact congrArg IU321.shape (funext fun z => by cases z <;> rfl)

theorem key_transport (r : Rule) {x y u v : Vec M}
    (hx : x 0 ≠ x 1) (hy : y 0 ≠ y 1)
    (h : closed M (joint M u v) = closed M (joint M x y)) :
    actual M r (upair M u) = actual M r (upair M v) ↔
    actual M r (upair M x) = actual M r (upair M y) := by
  obtain ⟨p,q,k⟩ := decode_pair M hx hy
  exact (compare_keys M r (h.trans k)).trans (compare_keys M r k).symm

theorem distinct_internal {r s : Rule}
    (h : ∀ x y, Legal M x → Legal M y →
      (actual M r (upair M x) = actual M r (upair M y) ↔
       actual M s (upair M x) = actual M s (upair M y))) : r = s := by
  apply key_injective
  intro p q
  obtain ⟨x,y,hx,hy,e⟩ := encode_pair M p q
  exact (compare_keys M r e).symm.trans ((h x y hx hy).trans (compare_keys M s e))

end IU322.Internal
