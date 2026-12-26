import Init

/-! §6.3.3. Internal graphs over a membership structure. -/
namespace IU633
universe u
variable {V : Type u}

inductive T (V : Type u) where
  | c (x : V) | v (i : Nat) | p (x y : T V)
inductive F (V : Type u) where
  | mem (x y : T V) | eq (x y : T V)
  | conj (a b : F V) | disj (a b : F V) | iff (a b : F V)
  | ex (a : F V) | all (a : F V) | neg (a : F V)
  | imp (a b : F V)

def val (op : V → V → V) (s : Nat → V) : T V → V
  | .c x => x
  | .v i => s i
  | .p x y => op (val op s x) (val op s y)
def push (x : V) (s : Nat → V) : Nat → V
  | 0 => x
  | n+1 => s n
def sat (r : V → V → Prop) (op : V → V → V) (s : Nat → V) : F V → Prop
  | .mem x y => r (val op s x) (val op s y)
  | .eq x y => val op s x = val op s y
  | .conj a b => sat r op s a ∧ sat r op s b
  | .disj a b => sat r op s a ∨ sat r op s b
  | .iff a b => sat r op s a ↔ sat r op s b
  | .ex a => ∃ x, sat r op (push x s) a
  | .all a => ∀ x, sat r op (push x s) a
  | .neg a => ¬ sat r op s a
  | .imp a b => sat r op s a → sat r op s b

/-- Definitional expansion of a fragment of ZF. Separation ranges over syntax. -/
structure M (V : Type u) where
  r : V → V → Prop
  up : V → V → V
  op : V → V → V
  prod : V → V → V
  pow : V → V
  ext : ∀ {a b}, (∀ x, r x a ↔ r x b) → a = b
  asym : ∀ x y, r x y → ¬ r y x
  up_spec : ∀ x a b, r x (up a b) ↔ x = a ∨ x = b
  kur : ∀ a b, op a b = up (up a a) (up a b)
  prod_spec : ∀ z a b, r z (prod a b) ↔ ∃ x y, z = op x y ∧ r x a ∧ r y b
  pow_spec : ∀ x a, r x (pow a) ↔ ∀ i, r i x → r i a
  sep : ∀ a (φ : F V), ∃ b, ∀ x, r x b ↔ r x a ∧ sat r op (fun _ => x) φ

namespace M
variable (m : M V)
local infix:50 " ∈ₘ " => m.r
local notation "⟪" x "," y "⟫" => m.op x y

theorem inj {a b c d : V} (h : ⟪a,b⟫ = ⟪c,d⟫) : a = c ∧ b = d := by
  rw [m.kur, m.kur] at h
  have swap {w x y z : V} (e : m.up w x = m.up y z) :
      (w = y ∨ w = z) ∧ (z = w ∨ z = x) := by
    constructor
    · apply (m.up_spec _ _ _).mp
      rw [← e]
      exact (m.up_spec _ _ _).mpr (.inl rfl)
    · apply (m.up_spec _ _ _).mp
      rw [e]
      exact (m.up_spec _ _ _).mpr (.inr rfl)
  have ac : a = c := by
    cases (swap h).1 with
    | inl e => exact (swap e).1.elim id id
    | inr e => exact ((swap e.symm).1.elim id id).symm
  subst c
  have sub {x y : V} (e : m.up (m.up a a) (m.up a x) = m.up (m.up a a) (m.up a y)) :
      y = a ∨ y = x := by
    cases (swap e).2 with
    | inl v => exact .inl ((swap v.symm).2.elim id id)
    | inr v => exact (swap v.symm).2
  exact ⟨rfl, (sub h.symm).elim (fun u => (sub h).elim (fun v => u.trans v.symm) Eq.symm) id⟩

def edge (e q a h t : V) := ⟪⟪q,a⟫,⟪h,t⟫⟫ ∈ₘ e

/-- The two blocks encode the tag graph and the literal row-equality relation. -/
def cell (e z o q i : V) : Prop := ∃ a b h,
  (i = ⟪z,⟪a,b⟫⟫ ∧ m.edge e q a h b) ∨
  (i = ⟪o,⟪a,b⟫⟫ ∧ ∃ t u, m.edge e q a h t ∧ m.edge e q b h u)

def vec (e z o I q w : V) := ∀ i, i ∈ₘ w ↔ i ∈ₘ I ∧ m.cell e z o q i

open T F
def atom (e : V) (q a h t : T V) := mem (p (p q a) (p h t)) (c e)
def test (e z o : V) (q q' i : T V) : F V :=
  ex (ex (ex (disj
    (conj (eq i (p (c z) (p (v 2) (v 1)))) (atom e q (v 2) (v 0) (v 1)))
    (conj (eq i (p (c o) (p (v 2) (v 1))))
      (ex (ex (conj (atom e q' (v 4) (v 2) (v 1)) (atom e q' (v 3) (v 2) (v 0)))))))))

def index (K z o : V) := m.prod (m.up z o) (m.prod K K)

theorem joint (Q K e z o : V) :
    let I := m.index K z o
    ∃ g, (∀ x, x ∈ₘ g ↔ ∃ q w, x = ⟪q,w⟫ ∧ q ∈ₘ Q ∧ m.vec e z o I q w) ∧
      ∀ q, q ∈ₘ Q → ∃ w, ⟪q,w⟫ ∈ₘ g ∧ ∀ w', ⟪q,w'⟫ ∈ₘ g → w' = w := by
  let I := m.index K z o
  let φ := ex (ex (conj (eq (v 2) (p (v 1) (v 0)))
    (all (F.iff (mem (v 0) (v 1)) (conj (mem (v 0) (c I))
      (test e z o (v 5) (v 7) (v 3)))))))
  obtain ⟨g, hg⟩ := m.sep (m.prod Q (m.pow I)) φ
  have law (x : V) : x ∈ₘ g ↔ ∃ q w, x = ⟪q,w⟫ ∧ q ∈ₘ Q ∧ m.vec e z o I q w := by
    rw [hg, m.prod_spec]
    change ((∃ q w, x = ⟪q,w⟫ ∧ q ∈ₘ Q ∧ w ∈ₘ m.pow I) ∧
      ∃ q w, x = ⟪q,w⟫ ∧ m.vec e z o I q w) ↔ _
    constructor
    · rintro ⟨⟨a, b, ha, hQ, _⟩, q, w, hx, hw⟩
      exact ⟨q, w, hx, (m.inj (ha.symm.trans hx)).1 ▸ hQ, hw⟩
    · rintro ⟨q, w, hx, hQ, hw⟩
      exact ⟨⟨q, w, hx, hQ, (m.pow_spec w I).mpr fun i hi => ((hw i).mp hi).1⟩,
        q, w, hx, hw⟩
  refine ⟨g, law, ?_⟩
  intro q hq
  obtain ⟨w, hw⟩ := m.sep I (test e z o (c q) (c q) (v 3))
  change m.vec e z o I q w at hw
  refine ⟨w, (law _).mpr ⟨q, w, rfl, hq, hw⟩, ?_⟩
  intro w' h'
  obtain ⟨a, b, he, _, hb⟩ := (law _).mp h'
  obtain ⟨rfl, rfl⟩ := m.inj he
  exact m.ext fun i => (hb i).trans (hw i).symm

def single (f : V) := ∀ {x y u}, ⟪x,y⟫ ∈ₘ f → ⟪x,u⟫ ∈ₘ f → y = u

theorem decode {K e z o q w a b h h' t t' : V}
    (d : z ≠ o) (f : m.single e) (hw : m.vec e z o (m.index K z o) q w)
    (ha : a ∈ₘ K) (hb : b ∈ₘ K) (u : m.edge e q a h t) (v' : m.edge e q b h' t') :
    (⟪z,⟪a,b⟫⟫ ∈ₘ w ↔ t = b) ∧ (⟪o,⟪a,b⟫⟫ ∈ₘ w ↔ h = h') := by
  have coord (j : V) (hj : j = z ∨ j = o) : ⟪j,⟪a,b⟫⟫ ∈ₘ m.index K z o :=
    (m.prod_spec _ _ _).mpr ⟨j, _, rfl, (m.up_spec _ _ _).mpr hj,
      (m.prod_spec _ _ _).mpr ⟨a, b, rfl, ha, hb⟩⟩
  constructor
  · constructor
    · intro hx
      obtain ⟨x, y, k, ⟨hp, he⟩ | ⟨hp, _⟩⟩ := ((hw _).mp hx).2
      · obtain ⟨rfl, rfl⟩ := m.inj (m.inj hp).2
        exact (m.inj (f u he)).2
      · exact (d (m.inj hp).1).elim
    · rintro rfl
      exact (hw _).mpr ⟨coord _ (.inl rfl), a, t, h, .inl ⟨rfl, u⟩⟩
  · constructor
    · intro hx
      obtain ⟨x, y, k, ⟨hp, _⟩ | ⟨hp, _, _, hx', hy'⟩⟩ := ((hw _).mp hx).2
      · exact (d (m.inj hp).1.symm).elim
      · obtain ⟨rfl, rfl⟩ := m.inj (m.inj hp).2
        exact (m.inj (f u hx')).1.trans (m.inj (f hy' v')).1
    · rintro rfl
      exact (hw _).mpr ⟨coord _ (.inr rfl), a, b, h, .inr ⟨rfl, t, t', u, v'⟩⟩

def sub (X Y : V) := ∀ x, x ∈ₘ X → x ∈ₘ Y
def least (I : V) (L : V → V → Prop) :=
  ∀ X, m.sub X I → (∃ x, x ∈ₘ X) → ∃ x, x ∈ₘ X ∧ ∀ y, y ∈ₘ X → x = y ∨ L x y

def lex (L H : V → V → Prop) (x y : V) :=
  ∃ a b c d, x = ⟪a,b⟫ ∧ y = ⟪c,d⟫ ∧ (L a c ∨ (a = c ∧ H b d))

theorem least_prod {A B : V} {L H : V → V → Prop} (l : m.least A L) (h : m.least B H) :
    m.least (m.prod A B) (m.lex L H) := by
  rintro X subX ⟨x, hx⟩
  obtain ⟨a, b, rfl, ha, _⟩ := (m.prod_spec _ _ _).mp (subX x hx)
  obtain ⟨U, hu⟩ := m.sep A (ex (mem (p (v 1) (v 0)) (c X)))
  change ∀ t, t ∈ₘ U ↔ t ∈ₘ A ∧ ∃ u, ⟪t,u⟫ ∈ₘ X at hu
  obtain ⟨r, hr, low⟩ := l U (fun t ht => ((hu t).mp ht).1) ⟨a, (hu _).mpr ⟨ha,b,hx⟩⟩
  obtain ⟨t, ht⟩ := ((hu r).mp hr).2
  obtain ⟨i, j, he, _, hj⟩ := (m.prod_spec _ _ _).mp (subX _ ht)
  obtain ⟨rfl,rfl⟩ := m.inj he
  obtain ⟨W, hw⟩ := m.sep B (mem (p (c r) (v 0)) (c X))
  change ∀ y, y ∈ₘ W ↔ y ∈ₘ B ∧ ⟪r,y⟫ ∈ₘ X at hw
  obtain ⟨s, hs, small⟩ := h W (fun y hy => ((hw y).mp hy).1) ⟨t,(hw t).mpr ⟨hj,ht⟩⟩
  refine ⟨_, ((hw s).mp hs).2, ?_⟩
  intro y hy
  obtain ⟨c', d, rfl, hc, hd⟩ := (m.prod_spec _ _ _).mp (subX _ hy)
  rcases low c' ((hu _).mpr ⟨hc,d,hy⟩) with rfl | lt
  · rcases small d ((hw d).mpr ⟨hd,hy⟩) with rfl | lt
    · exact .inl rfl
    · exact .inr ⟨_,_,_,_,rfl,rfl,.inr ⟨rfl,lt⟩⟩
  · exact .inr ⟨_,_,_,_,rfl,rfl,.inl lt⟩

def before (L : V → V → Prop) (x y : V) :=
  ∃ i, ¬ i ∈ₘ x ∧ i ∈ₘ y ∧ ∀ j, L j i → (j ∈ₘ x ↔ j ∈ₘ y)

theorem compare_vec {I x y : V} {L : V → V → Prop} (l : m.least I L)
    (asym : ∀ a b, L a b → ¬ L b a) (hx : m.sub x I) (hy : m.sub y I) :
    x = y ∨ m.before L x y ∨ m.before L y x := by
  obtain ⟨D, hd⟩ := m.sep I (neg (F.iff (mem (v 0) (c x)) (mem (v 0) (c y))))
  change ∀ j, j ∈ₘ D ↔ j ∈ₘ I ∧ ¬ (j ∈ₘ x ↔ j ∈ₘ y) at hd
  have diff (j : V) (hj : ¬ (j ∈ₘ x ↔ j ∈ₘ y)) : j ∈ₘ D :=
    (hd j).mpr ⟨Classical.byContradiction fun hn =>
      hj ⟨fun a => (hn (hx _ a)).elim, fun b => (hn (hy _ b)).elim⟩, hj⟩
  by_cases u : ∃ j, j ∈ₘ D
  · obtain ⟨i, hi, hl⟩ := l D (fun j hj => ((hd _).mp hj).1) u
    have pr (j : V) (hji : L j i) : j ∈ₘ x ↔ j ∈ₘ y := by
      apply Classical.byContradiction
      intro n
      rcases hl j (diff j n) with rfl | he
      · exact asym _ _ hji hji
      · exact asym _ _ he hji
    have ne := ((hd i).mp hi).2
    by_cases h : i ∈ₘ x
    · exact .inr (.inr ⟨i, fun k => ne (iff_of_true h k), h, fun j t => (pr j t).symm⟩)
    · exact .inr (.inl ⟨i, h, Classical.byContradiction fun k => ne (iff_of_false h k), pr⟩)
  · exact .inl (m.ext fun j => Classical.byContradiction fun n => u ⟨j, diff j n⟩)

def ordinal (K : V) := (∀ x, x ∈ₘ K → m.sub x K ∧ ∀ y, y ∈ₘ x → m.sub y x) ∧ m.least K m.r
def limit (K : V) := m.ordinal K ∧ (∃ x, x ∈ₘ K) ∧ ∀ x, x ∈ₘ K → ∃ y, y ∈ₘ K ∧ x ∈ₘ y

theorem lex_asym {L H : V → V → Prop} (l : ∀ a b, L a b → ¬ L b a)
    (h : ∀ a b, H a b → ¬ H b a) : ∀ x y, m.lex L H x y → ¬ m.lex L H y x := by
  rintro _ _ ⟨a,b,c',d,rfl,rfl,u⟩ ⟨_,_,_,_,e,f,w⟩
  obtain ⟨rfl,rfl⟩ := m.inj e
  obtain ⟨rfl,rfl⟩ := m.inj f
  rcases u with t | ⟨rfl,t⟩
  · rcases w with s | ⟨rfl,_⟩
    · exact l _ _ t s
    · exact l _ _ t t
  · rcases w with s | ⟨_,s⟩
    · exact l _ _ s s
    · exact h _ _ t s

theorem before_asym {I x y : V} {L : V → V → Prop} (l : m.least I L)
    (hx : m.sub x I) (hy : m.sub y I) : m.before L x y → ¬ m.before L y x := by
  rintro ⟨i, hi, hiy, p'⟩ ⟨j, hj, hjx, q⟩
  have sub' : m.sub (m.up i j) I := by
    intro a ha
    rcases (m.up_spec _ _ _).mp ha with rfl | rfl
    · exact hy _ hiy
    · exact hx _ hjx
  obtain ⟨k,hk,h⟩ := l _ sub' ⟨i, (m.up_spec _ _ _).mpr (.inl rfl)⟩
  rcases (m.up_spec _ _ _).mp hk with rfl | rfl
  · rcases h j ((m.up_spec _ _ _).mpr (.inr rfl)) with rfl | lt
    · exact hj hiy
    · exact hi ((q _ lt).mp hiy)
  · rcases h i ((m.up_spec _ _ _).mpr (.inl rfl)) with rfl | lt
    · exact hi hjx
    · exact hj ((p' _ lt).mp hjx)

def order := m.lex m.r (m.lex m.r m.r)

theorem index_least {K z o : V} (hk : m.ordinal K) (ho : z ∈ₘ o) :
    m.least (m.index K z o) m.order := by
  apply m.least_prod _ (m.least_prod hk.2 hk.2)
  rintro X hX ⟨x,hx⟩
  by_cases hz : z ∈ₘ X
  · refine ⟨z,hz,?_⟩
    intro b hb
    rcases (m.up_spec _ _ _).mp (hX b hb) with rfl | rfl
    · exact .inl rfl
    · exact .inr ho
  · have eq (b : V) (hb : b ∈ₘ X) : b = o := by
      rcases (m.up_spec _ _ _).mp (hX b hb) with rfl | e
      · exact (hz hb).elim
      · exact e
    exact ⟨x,hx,fun y hy => .inl ((eq x hx).trans (eq y hy).symm)⟩

def earlier : F V :=
  let lt := disj (mem (v 3) (v 1)) (conj (eq (v 3) (v 1)) (mem (v 2) (v 0)))
  let pairs (x y : T V) (f : F V) := ex (ex (ex (ex (conj (eq x (p (v 3) (v 2)))
    (conj (eq y (p (v 1) (v 0))) f)))))
  pairs (v 4) (v 5) (disj (mem (v 3) (v 1)) (conj (eq (v 3) (v 1))
    (pairs (v 6) (v 4) lt)))

def cmp : F V :=
  ex (ex (conj (eq (v 2) (p (v 1) (v 0)))
    (ex (conj (neg (mem (v 0) (v 2))) (conj (mem (v 0) (v 1))
      (all (imp earlier (F.iff (mem (v 0) (v 3)) (mem (v 0) (v 2))))))))))

theorem comparisons (I : V) : ∃ B, m.sub B (m.prod (m.pow I) (m.pow I)) ∧
    ∀ x y, m.sub x I → m.sub y I → (⟪x,y⟫ ∈ₘ B ↔ m.before m.order x y) := by
  have lt (j i : V) (s : Nat → V) : sat m.r m.op (push j (push i s)) earlier ↔ m.order j i := Iff.rfl
  obtain ⟨B,hB⟩ := m.sep (m.prod (m.pow I) (m.pow I)) cmp
  refine ⟨B, fun x hx => ((hB x).mp hx).1, ?_⟩
  intro x y hx hy
  rw [hB]
  constructor
  · rintro ⟨_,a,b,e,i,hi,hi',h⟩
    obtain ⟨rfl,rfl⟩ := m.inj e
    exact ⟨i,hi,hi',fun j hj => h j ((lt j i _).mpr hj)⟩
  · rintro ⟨i,hi,hi',h⟩
    exact ⟨(m.prod_spec _ _ _).mpr ⟨x,y,rfl,(m.pow_spec _ _).mpr hx,(m.pow_spec _ _).mpr hy⟩,
      x,y,rfl,i,hi,hi',fun j hj => h j ((lt j i _).mp hj)⟩

def fn (g X Y : V) := m.sub g (m.prod X Y) ∧ m.single g ∧
  ∀ x, x ∈ₘ X → ∃ y, y ∈ₘ Y ∧ ⟪x,y⟫ ∈ₘ g
def emb (g X Y : V) := m.fn g X Y ∧ ∀ x y u, ⟪x,u⟫ ∈ₘ g → ⟪y,u⟫ ∈ₘ g → x = y
def full (Y X : V) := m.sub X Y ∧ ∃ g, m.emb g Y X ∧
  ∀ x, x ∈ₘ X → ∃ y, y ∈ₘ Y ∧ ⟪y,x⟫ ∈ₘ g
def count (N X : V) := ∃ g, m.emb g X N

def quotient (N z o Q : V) := ∀ q, q ∈ₘ Q ↔ ∃ x, m.fn x N (m.up z o) ∧
  ∀ y, y ∈ₘ q ↔ m.fn y N (m.up z o) ∧ ∃ n, n ∈ₘ N ∧
    ∀ i, i ∈ₘ N → ¬ i ∈ₘ n → ∀ b, ⟪i,b⟫ ∈ₘ x ↔ ⟪i,b⟫ ∈ₘ y

def omegaCofinal (N K : V) := ∃ g, m.fn g N K ∧
  ∀ a, a ∈ₘ K → ∃ i b, ⟪i,b⟫ ∈ₘ g ∧ a ∈ₘ b

def partition (N K P : V) := m.count N P ∧
  (∀ i, i ∈ₘ P → m.sub i K ∧ (∃ b, b ∈ₘ K ∧ m.sub i b) ∧
    ∀ a b c, a ∈ₘ i → c ∈ₘ i → a ∈ₘ b → b ∈ₘ c → b ∈ₘ i) ∧
  ∀ t, t ∈ₘ K → ∃ i, i ∈ₘ P ∧ t ∈ₘ i ∧ ∀ j, j ∈ₘ P → t ∈ₘ j → j = i

/-- The section at an empty intersection imposes no requirement. -/
def retained (Q K A P T : V) := m.full K T ∧
  ∀ i, i ∈ₘ P → (∃ t, t ∈ₘ T ∧ t ∈ₘ i) → ∃ R, m.full Q R ∧
    ∀ q t, q ∈ₘ R → t ∈ₘ T → t ∈ₘ i → ⟪q,t⟫ ∈ₘ A

def rectangles (N Q K A : V) :=
  (∃ D U, m.count N D ∧
    (∀ x, x ∈ₘ D → ∃ R B, x = ⟪R,B⟫ ∧ m.full Q R ∧ m.sub B K ∧ m.sub (m.prod R B) A) ∧
    (∀ t, t ∈ₘ U ↔ ∃ R B, ⟪R,B⟫ ∈ₘ D ∧ t ∈ₘ B) ∧ m.full K U) ∧
  (¬ m.omegaCofinal N K → ∃ R B, m.full Q R ∧ m.full K B ∧ m.sub (m.prod R B) A) ∧
  (m.omegaCofinal N K → ∀ P, m.partition N K P → ∃ T, m.retained Q K A P T)

def statement := ∀ N z o Q K A, (∀ x, ¬ x ∈ₘ z) → o = m.up z z →
  m.limit N → (∀ n, n ∈ₘ N → ¬ m.limit n) → m.quotient N z o Q →
  m.ordinal K → N ∈ₘ K → (∀ a, a ∈ₘ K → ¬ m.full K a) →
  m.full (m.prod Q K) A → m.rectangles N Q K A

end M
end IU633
