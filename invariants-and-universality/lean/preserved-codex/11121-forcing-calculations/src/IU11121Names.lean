import IU11121Countable

/-! Ground names over the original, potentially nonstandard membership structure.
Each name is a ground set. A condition is represented by its ground object.
Equality certificates are ground sets of triples, closed under matching
children below any stronger condition. No external rank recursion is used. -/
open IU16410 Set
namespace IU11121.Forcing

structure Order (M : Sets.{0}) where
  valid : M.obj → Prop
  below : M.obj → M.obj → Prop
  refl : ∀ p, valid p → below p p
  trans : ∀ {p q r}, valid p → valid q → valid r → below p q → below q r → below p r

variable {M : Sets.{0}} (P : Order M)

def Refines (p q : M.obj) := P.valid p ∧ P.valid q ∧ P.below p q

variable {P} {p q r x y z : M.obj}
theorem Refines.trans (h : Refines P p q) (g : Refines P q r) : Refines P p r :=
  ⟨h.1,g.2.1,P.trans h.1 h.2.1 g.2.1 h.2.2 g.2.2⟩

theorem self (hp : P.valid p) : Refines P p p := ⟨hp,hp,P.refl _ hp⟩

variable (P)
def Entry (p a x : M.obj) : Prop := ∃ t, Refines P p t ∧ M.atPair x a t

/-- A single back-and-forth step for an atomic relation on ground names. -/
def Forward (R : M.obj → M.obj → M.obj → Prop) (p x y : M.obj) : Prop :=
  ∀ q a, Refines P q p → Entry P q a x →
    ∃ r b, Refines P r q ∧ Entry P r b y ∧ R r a b

def Triples (c p a b : M.obj) : Prop :=
  P.valid p ∧ M.atPair c p (M.ordered a b)

def Certificate (c : M.obj) : Prop :=
  ∀ p a b, Triples P c p a b →
    Forward P (Triples P c) p a b ∧ Forward P (Triples P c) p b a

/-- Close coded bisimulations under weakening of the semantic claim to a
stronger condition and under the rules for equality. -/
inductive Matches : M.obj → M.obj → M.obj → Prop
  | same (p x : M.obj) : Matches p x x
  | coded {c p q x y : M.obj} : Refines P p q → Certificate P c → Triples P c q x y → Matches p x y
  | flip {p x y : M.obj} : Matches p x y → Matches p y x
  | chain {p x y z : M.obj} : Matches p x y → Matches p y z → Matches p x z

def InName (p x y : M.obj) : Prop := ∃ b, Entry P p b y ∧ Matches P p x b

variable {P}
theorem Entry.mono (h : Entry P p x y) (le : Refines P q p) : Entry P q x y := by
  obtain ⟨t,ht,e⟩ := h
  exact ⟨t,le.trans ht,e⟩

theorem Matches.mono (h : Matches P p x y) (le : Refines P q p) : Matches P q x y := by
  induction h with
  | same => exact .same _ _
  | coded r c e => exact .coded (le.trans r) c e
  | flip _ ih => exact (ih le).flip
  | chain _ _ ih jh => exact (ih le).chain (jh le)

theorem InName.mono (h : InName P p x y) (le : Refines P q p) : InName P q x y := by
  obtain ⟨z,e,hz⟩ := h
  exact ⟨z,e.mono le,hz.mono le⟩

theorem compose_forward (h : Forward P (Matches P) p x y) (g : Forward P (Matches P) p y z) :
    Forward P (Matches P) p x z := by
  intro q a le e
  obtain ⟨r,b,hr,eb,ab⟩ := h q a le e
  obtain ⟨s,c,hs,ec,bc⟩ := g r b (hr.trans le) eb
  exact ⟨s,c,hs.trans hr,ec,(ab.mono hs).chain bc⟩

theorem Matches.children (h : Matches P p x y) :
    Forward P (Matches P) p x y ∧ Forward P (Matches P) p y x := by
  induction h with
  | same =>
    constructor <;> exact fun q a h e => ⟨q,a,self h.1,e,.same _ _⟩
  | coded le cert tr =>
    have hc := cert _ _ _ tr
    constructor
    · intro q a h e
      obtain ⟨r,b,hr,eb,ab⟩ := hc.1 _ _ (h.trans le) e
      exact ⟨r,b,hr,eb,.coded (self hr.1) cert ab⟩
    · intro q a h e
      obtain ⟨r,b,hr,eb,ab⟩ := hc.2 _ _ (h.trans le) e
      exact ⟨r,b,hr,eb,.coded (self hr.1) cert ab⟩
  | flip _ ih => exact ih.symm
  | chain _ _ ih jh => exact ⟨compose_forward ih.1 jh.1,compose_forward jh.2 ih.2⟩

variable (P)
def Forces (s : ℕ → M.obj) : Formula → M.obj → Prop
  | .eq i j,p => Matches P p (s i) (s j)
  | .mem i j,p => InName P p (s i) (s j)
  | .bot,_ => False
  | .imp a b,p => ∀ q, Refines P q p → Forces s a q → ∃ r, Refines P r q ∧ Forces s b r
  | .all a,p => ∀ x q, Refines P q p → ∃ r, Refines P r q ∧ Forces (push x s) a r

theorem monotone (s : ℕ → M.obj) (a : Formula) (h : Forces P s a p)
    (le : Refines P q p) : Forces P s a q := by
  cases a with
  | eq => exact Matches.mono h le
  | mem => exact InName.mono h le
  | bot => exact h
  | imp => exact fun _ g => h _ (g.trans le)
  | all => exact fun x _ g => h x _ (g.trans le)

theorem finite (a : Formula) (s t : ℕ → M.obj) (h : Hull.Agree (Hull.width a) s t) :
    Forces P s a = Forces P t a := by
  induction a generalizing s t with
  | eq i j | mem i j =>
    funext p
    rw [Forces,Forces,h i (Nat.lt_succ_of_le (le_max_left i j)),
      h j (Nat.lt_succ_of_le (le_max_right i j))]
  | bot => rfl
  | imp a b ih jh =>
    funext p
    simp only [Forces,ih s t (fun _ h' => h _ (lt_of_lt_of_le h' (le_max_left _ _))),
      jh s t (fun _ h' => h _ (lt_of_lt_of_le h' (le_max_right _ _)))]
  | all a ih =>
    funext p
    simp only [Forces,fun x => ih _ _ (Hull.extend h x)]

end IU11121.Forcing
