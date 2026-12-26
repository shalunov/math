import IU822ZF

/-! The internal closure follows all nine constructors of Nat.RecursiveIn
in Mathlib/Computability/RecursiveIn, with graphs as members of the model. -/

namespace IU822Internal
universe u
variable {M : Type u} [L.Structure M]

namespace Oracle

def partialGraph (f : M) : Prop :=
  (∀ p, mem p f → ∃ i b, nat i ∧ nat b ∧ orderedPair p i b) ∧
  ∀ i b c, app f i b → app f i c → b = c

/-- The graph of Nat.pair using internal arithmetic and order. -/
def pairCode (a b p : M) : Prop :=
  nat a ∧ nat b ∧ nat p ∧
    ((mem a b ∧ ∃ s, mul b b s ∧ add s a p) ∨
     (¬mem a b ∧ ∃ s t, mul a a s ∧ add s a t ∧ add t b p))

def realizes (g : M) (R : M → M → Prop) : Prop :=
  partialGraph g ∧ ∀ x y, nat x → nat y → (app g x y ↔ R x y)

/-- Run primitive recursion at ⟨a,n⟩ with an internal trace of length n+1. -/
def precRun (f h p y : M) : Prop :=
  ∃ a n z w len t b,
    pairCode a n p ∧ zero z ∧ omega w ∧ succ n len ∧
    graph t len w ∧ app f a b ∧ app t z b ∧ app t n y ∧
    ∀ i, mem i n → ∃ j u v k l, succ i j ∧ app t i u ∧
      app t j v ∧ pairCode i u k ∧ pairCode a k l ∧ app h l v

/-- All earlier tests must have terminated with nonzero output. -/
def searchRun (f a n : M) : Prop :=
  ∃ len w t z, succ n len ∧ omega w ∧ graph t len w ∧
    zero z ∧ app t n z ∧
    (∀ i, mem i len → ∃ k v, pairCode a i k ∧ app f k v ∧ app t i v) ∧
    ∀ i, mem i n → ¬app t i z

def basic (g : M) : Prop :=
  realizes g (fun _ y => zero y) ∨
  realizes g succ ∨
  realizes g (fun p a => ∃ b, pairCode a b p) ∨
  realizes g (fun p b => ∃ a, pairCode a b p)

def combine (f h g : M) : Prop :=
  realizes g (fun x y => ∃ a b, app f x a ∧ app h x b ∧ pairCode a b y) ∨
  realizes g (fun x y => ∃ z, app h x z ∧ app f z y) ∨
  realizes g (precRun f h)

/-- Closure under the four basic graphs, the three binary constructors,
    and minimization. The oracle is inserted separately. -/
def closed (C : M) : Prop :=
  (∀ g, basic g → mem g C) ∧
  (∀ f h g, mem f C → partialGraph f → mem h C → partialGraph h →
    combine f h g → mem g C) ∧
  ∀ f g, mem f C → partialGraph f → realizes g (searchRun f) → mem g C

/-- Internal least closure, using all member sets of the structure. -/
def recursiveIn (f oracle : M) : Prop :=
  ∀ C : M, closed C → mem oracle C → mem f C

theorem recursiveIn.refl (x : M) : recursiveIn x x :=
  fun _ _ hx => hx

theorem recursiveIn.trans {x y z : M} (hxy : recursiveIn x y) (hyz : recursiveIn y z) :
    recursiveIn x z :=
  fun C hC hz => hxy C hC (hyz C hC hz)

theorem basic.recursiveIn {x : M} (hx : basic x) (y : M) : recursiveIn x y :=
  fun _ hC _ => hC.1 _ hx

theorem combine.recursiveIn {f h g y : M} (hg : combine f h g)
    (pf : partialGraph f) (ph : partialGraph h)
    (hf : recursiveIn f y) (hh : recursiveIn h y) : recursiveIn g y :=
  fun C hC hy => hC.2.1 _ _ _ (hf C hC hy) pf (hh C hC hy) ph hg

theorem search_recursiveIn {f g y : M} (hg : realizes g (searchRun f))
    (pf : partialGraph f) (hf : recursiveIn f y) : recursiveIn g y :=
  fun C hC hy => hC.2.2 _ _ (hf C hC hy) pf hg

end Oracle

def turingLe (x y : M) : Prop :=
  binary x ∧ binary y ∧ Oracle.recursiveIn x y

def degreeOf (d x : M) : Prop :=
  binary x ∧ ∀ y, mem y d ↔ turingLe y x ∧ turingLe x y

def degree (d : M) : Prop := ∃ x, degreeOf d x

def above (d b : M) : Prop := ∃ x, mem x d ∧ turingLe b x

def interleave (j c r : M) : Prop :=
  binary j ∧ binary c ∧ binary r ∧
    ∀ n, nat n → ∃ e o, add n n e ∧ succ e o ∧
      ∀ v, (app j e v ↔ app c n v) ∧ (app j o v ↔ app r n v)

def aboveJoin (d c r : M) : Prop := ∃ j, interleave j c r ∧ above d j

theorem turingLe.refl {x : M} (hx : binary x) : turingLe x x :=
  ⟨hx, hx, Oracle.recursiveIn.refl x⟩

theorem turingLe.trans {x y z : M} (hxy : turingLe x y) (hyz : turingLe y z) :
    turingLe x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem degreeOf.mem_self {d x : M} (h : degreeOf d x) : mem x d :=
  (h.2 x).mpr ⟨turingLe.refl h.1, turingLe.refl h.1⟩

theorem degreeOf.changeRepresentative {d x y : M} (h : degreeOf d x)
    (hy : mem y d) : degreeOf d y := by
  obtain ⟨hyx, hxy⟩ := (h.2 y).mp hy
  refine ⟨hyx.1, fun z => ?_⟩
  rw [h.2 z]
  exact ⟨fun hz => ⟨hz.1.trans hxy, hyx.trans hz.2⟩,
    fun hz => ⟨hz.1.trans hyx, hxy.trans hz.2⟩⟩

theorem degree.hasRepresentative {d : M} (hd : degree d) : ∃ x, mem x d := by
  obtain ⟨x, hx⟩ := hd
  exact ⟨x, hx.mem_self⟩

theorem degree.representative {d x : M} (hd : degree d) (hx : mem x d) :
    degreeOf d x := by
  obtain ⟨_, h⟩ := hd
  exact h.changeRepresentative hx

theorem degree.mem_binary {d x : M} (hd : degree d) (hx : mem x d) : binary x :=
  (hd.representative hx).1

theorem degreeOf.above_iff {d x : M} (hd : degreeOf d x) (b : M) :
    above d b ↔ turingLe b x := by
  constructor
  · rintro ⟨y, hy, hby⟩
    exact hby.trans ((hd.2 y).mp hy).1
  · exact fun h => ⟨x, hd.mem_self, h⟩

theorem degreeOf.aboveJoin_iff {d x : M} (hd : degreeOf d x) (c r : M) :
    aboveJoin d c r ↔ ∃ j, interleave j c r ∧ turingLe j x := by
  unfold aboveJoin
  simp only [hd.above_iff]

theorem above.downward {d b a : M} (hb : above d b) (ha : turingLe a b) :
    above d a := by
  obtain ⟨x, hx, hbx⟩ := hb
  exact ⟨x, hx, ha.trans hbx⟩

theorem degree.above_iff_all {d : M} (hd : degree d) (b : M) :
    above d b ↔ ∀ x, mem x d → turingLe b x := by
  constructor
  · intro h x hx
    exact ((hd.representative hx).above_iff b).mp h
  · intro h
    obtain ⟨x, hx⟩ := hd.hasRepresentative
    exact ⟨x, hx, h x hx⟩

theorem degreeOf.unique (hzf : FirstOrder.Language.Theory.Model M zf) {d d' x : M}
    (hd : degreeOf d x) (hd' : degreeOf d' x) : d = d' :=
  zf_extensionality hzf d d' (fun y => (hd.2 y).trans (hd'.2 y).symm)

theorem degreeOf.eq_iff (hzf : FirstOrder.Language.Theory.Model M zf) {d d' x y : M}
    (hd : degreeOf d x) (hd' : degreeOf d' y) :
    d = d' ↔ turingLe x y ∧ turingLe y x := by
  constructor
  · rintro rfl
    exact (hd'.2 x).mp hd.mem_self
  · intro he
    exact degreeOf.unique hzf hd (hd'.changeRepresentative ((hd'.2 x).mpr he))

namespace Oracle

theorem orderedPair_inj {p x y x' y' : M} (h : orderedPair p x y)
    (h' : orderedPair p x' y') : x = x' ∧ y = y' := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  obtain ⟨s', t', hs', ht', hp'⟩ := h'
  have ex : x' = x := by
    have hsp : mem s p := (hp s).mpr (Or.inl rfl)
    have hm : mem x' s := by
      rcases (hp' s).mp hsp with he | he
      · rw [he]; exact (hs' _).mpr (Or.inl rfl)
      · rw [he]; exact (ht' _).mpr (Or.inl rfl)
    exact ((hs x').mp hm).elim id id
  subst x'
  refine ⟨rfl, ?_⟩
  have ay : y = x ∨ y = y' := by
    have hyt := (ht y).mpr (Or.inr rfl)
    rcases (hp' t).mp ((hp t).mpr (Or.inr rfl)) with he | he
    · rw [he] at hyt
      exact Or.inl (((hs' _).mp hyt).elim id id)
    · rw [he] at hyt
      exact (ht' _).mp hyt
  rcases ay with rfl | hy
  · have hyt' := (ht' y').mpr (Or.inr rfl)
    rcases (hp t').mp ((hp' t').mpr (Or.inr rfl)) with he | he
    · rw [he] at hyt'
      exact (((hs _).mp hyt').elim id id).symm
    · rw [he] at hyt'
      exact (((ht _).mp hyt').elim id id).symm
  · exact hy

theorem bit_mem_omega (hzf : FirstOrder.Language.Theory.Model M zf)
    {w x : M} (hw : omega w) (hx : bit x) : mem x w := by
  obtain ⟨z, hz, hzW⟩ := hw.1.1
  have uz : ∀ a, zero a → a = z :=
    fun a ha => zf_extensionality hzf a z (fun i =>
      ⟨fun h => (ha i h).elim, fun h => (hz i h).elim⟩)
  rcases hx with h | ⟨e, he, hs⟩
  · rw [uz _ h]; exact hzW
  · rw [uz _ he] at hs
    obtain ⟨y, hy, hyW⟩ := hw.1.2 z hzW
    rw [zf_extensionality hzf x y (fun i => (hs i).trans (hy i).symm)]
    exact hyW

theorem binary_partialGraph (hzf : FirstOrder.Language.Theory.Model M zf)
    {x : M} (hx : binary x) : partialGraph x := by
  obtain ⟨w, t, hw, ht, hg⟩ := hx
  constructor
  · intro p hp
    obtain ⟨i, b, hi, hb, hip⟩ := hg.1 p hp
    exact ⟨i, b, ⟨w, hw, hi⟩, ⟨w, hw, bit_mem_omega hzf hw ((ht _).mp hb)⟩, hip⟩
  · intro i b c hib hic
    have hi := hib
    obtain ⟨p, hp, hpx⟩ := hi
    obtain ⟨i', _, hi', _, hp'⟩ := hg.1 p hpx
    have hiw : mem i w := (orderedPair_inj hp hp').1.symm ▸ hi'
    exact (hg.2 i hiw).unique hib hic

/-- The third powerset of omega contains every partial graph on omega,
    including every internally coded binary real. -/
theorem graph_bound (hzf : FirstOrder.Language.Theory.Model M zf)
    {w : M} (hw : omega w) : ∃ C : M, ∀ f, partialGraph f → mem f C := by
  obtain ⟨P, hP⟩ := zf_power hzf w
  obtain ⟨Q, hQ⟩ := zf_power hzf P
  obtain ⟨C, hC⟩ := zf_power hzf Q
  have hn : ∀ i, nat i → mem i w := by
    rintro i ⟨w', hw', hi⟩
    exact hw'.2 w hw.1 i hi
  refine ⟨C, fun f hf => (hC f).mpr ?_⟩
  intro p hp
  obtain ⟨i, b, hi, hb, s, t, hs, ht, hst⟩ := hf.1 p hp
  refine (hQ p).mpr ?_
  intro a ha
  refine (hP a).mpr ?_
  intro v hv
  rcases (hst a).mp ha with rfl | rfl
  · rcases (hs v).mp hv with rfl | rfl <;> exact hn _ hi
  · rcases (ht v).mp hv with rfl | rfl
    · exact hn _ hi
    · exact hn _ hb

theorem closed_of_graph_bound {C : M} (hC : ∀ f, partialGraph f → mem f C) :
    closed C := by
  refine ⟨?_, ?_, ?_⟩
  · rintro g (h | h | h | h) <;> exact hC _ h.1
  · rintro f k g _ _ _ _ (h | h | h) <;> exact hC _ h.1
  · intro f g _ _ h
    exact hC _ h.1

/-- An explicit nonvacuity check for the universal quantifier over families.
    The same family suffices for all binary oracles. -/
theorem closed_family_exists (hzf : FirstOrder.Language.Theory.Model M zf)
    {w : M} (hw : omega w) :
    ∃ C : M, closed C ∧ ∀ x, binary x → mem x C := by
  obtain ⟨C, hC⟩ := graph_bound hzf hw
  exact ⟨C, closed_of_graph_bound hC, fun x hx => hC x (binary_partialGraph hzf hx)⟩

theorem binary_oracle_family (hzf : FirstOrder.Language.Theory.Model M zf)
    {x : M} (hx : binary x) : ∃ C : M, closed C ∧ mem x C := by
  obtain ⟨w, _, hw, _⟩ := id hx
  obtain ⟨C, hc, him⟩ := closed_family_exists hzf hw
  exact ⟨C, hc, him x hx⟩

end Oracle

end IU822Internal
