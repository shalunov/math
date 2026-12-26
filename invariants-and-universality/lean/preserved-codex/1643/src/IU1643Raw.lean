import IU1643Powers

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL InvariantsUniversality.Chapter1
variable {D : Book} {M : Set V} {G : Set P}

def Has (R u : V) (p : P) := ZFSet.pair u (encode P p) ∈ R
def Holds (G : Set P) (R u : V) := ∃ p ∈ G, Has R u p
def On (D : Book) (R u : V) (p : P) := ∃ r, Ext D ⊤ p r ∧ Has R u r
def Can (D : Book) (R u : V) (p : P) := ∃ q, Ext D ⊤ q p ∧ On D R u q

def bit (D : Book) (R : V) (n : ℕ) : Vector D n := by
  let b (x : L n) (p : P) (y : ℕ) :=
    (y = 1 ∧ On D R (encode _ x) p) ∨ (y = 0 ∧ ¬Can D R (encode _ x) p)
  refine ⟨b,⟨?_,?_,?_⟩⟩
  · intro p x
    by_cases e : Can D R (encode _ x) p
    · obtain ⟨q,hq,v⟩ := e
      exact ⟨q,1,hq,Or.inl ⟨rfl,v⟩⟩
    exact ⟨p,0,refl ..,Or.inr ⟨rfl,e⟩⟩
  · intro x p y z a v
    rcases a with ⟨rfl,u⟩|⟨rfl,u⟩ <;> rcases v with ⟨rfl,w⟩|⟨rfl,w⟩
    · rfl
    · exact False.elim (w ⟨p,refl ..,u⟩)
    · exact False.elim (u ⟨p,refl ..,w⟩)
    · rfl
  · intro x p q y a h
    rcases a with ⟨rfl,r,e,w⟩|⟨rfl,no⟩
    · exact Or.inl ⟨rfl,r,trans h e,w⟩
    · exact Or.inr ⟨rfl,fun ⟨r,e,w⟩ => no ⟨r,trans e h,w⟩⟩

def key (x : A) (n y : ℕ) := ZFSet.pair (encode _ x)
  (ZFSet.pair (encode ℕ n) (encode ℕ y))

def leastRow (D : Book) (R : V) (x : A) : RealName D := by
  let c (n : ℕ) (p : P) (y : ℕ) := Can D R (key x n y) p
  let b (n : ℕ) (p : P) (y : ℕ) :=
    (On D R (key x n y) p ∧ ∀ z < y, ¬c n p z) ∨ (y = 0 ∧ ¬∃ z, c n p z)
  have back {n p q y} (h : Ext D ⊤ q p) (a : c n q y) : c n p y := by
    obtain ⟨r,e,w⟩ := a
    exact ⟨r,trans e h,w⟩
  refine ⟨b,⟨?_,?_,?_⟩⟩
  · intro p n
    by_cases e : ∃ y, c n p y
    · obtain ⟨q,hq,v⟩ := Nat.find_spec e
      exact ⟨q,Nat.find e,hq,Or.inl ⟨v,fun z hz a => Nat.find_min e hz (back hq a)⟩⟩
    exact ⟨p,0,refl ..,Or.inr ⟨rfl,e⟩⟩
  · intro n p y z a b'
    have le (l m : ℕ) (u : b n p l) (v : b n p m) : l ≤ m := by
      rcases u with ⟨on',no⟩|⟨rfl,_⟩
      · rcases v with ⟨w,_⟩|⟨_,none⟩
        · exact le_of_not_gt fun lt => no m lt ⟨p,refl ..,w⟩
        · exact False.elim (none ⟨l,p,refl ..,on'⟩)
      · exact Nat.zero_le _
    exact (le y z a b').antisymm (le z y b' a)
  · intro n p q y a h
    rcases a with ⟨⟨r,e,v⟩,no⟩|⟨rfl,no⟩
    · exact Or.inl ⟨⟨r,trans h e,v⟩,fun z hz a => no z hz (back h a)⟩
    · exact Or.inr ⟨rfl,fun ⟨z,e⟩ => no ⟨z,back h e⟩⟩

def witness (D : Book) (R u : V) (p : P) :=
  if h : On D R u p then h.choose else p

def rawRule (D : Book) (l : List V) : Set V :=
  let R := l.getD 0 ∅
  insert (encode _ (leastRow D R)) (insert
    (encode P (witness D R (l.getD 1 ∅) (decode P (l.getD 2 ∅))))
    (Set.range fun n => encode _ (bit D R n)))

theorem small_rawRule (D : Book) : FiniteArity (rawRule D) :=
  fun _ => ((Set.countable_range _).insert _).insert _

theorem on_holds (g : Ground D M G) (c : ClosedUnder M (rawRule D)) {R u : V}
    (hR : R ∈ M) (hu : u ∈ M) {p : P} (hp : p ∈ G) (a : On D R u p) : Holds G R u := by
  have e : encode P p ∈ M := g.generic.sub hp
  have sub := c [R,u,encode P p] (by simp [elem,hR,hu,e])
  simp only [rawRule,List.getD_cons_zero,List.getD_cons_succ,decode_encode] at sub
  have hw : encode P (witness D R u p) ∈ M := sub (Or.inr (Or.inl rfl))
  rw [witness,dite_eq_left a] at hw
  exact ⟨_,g.generic.weaker p hp _ hw a.choose_spec.1,a.choose_spec.2⟩

theorem pair_in (g : Ground D M G) {x y : V} (a : x ∈ M) (b : y ∈ M) :
    ZFSet.pair x y ∈ M :=
  g.elementary.terms [x,y] (by simp [elem,a,b]) (opair (.v 0) (.v 1))

def Graph (G : Set P) (R : V) (x : A) (u : ℕ → ℕ) :=
  ∀ n y, Holds G R (key x n y) ↔ u n = y

theorem raw_evaluation (g : Ground D M G) (c : ClosedUnder M (rawRule D))
    (nat : ∀ n, encode ℕ n ∈ M) {R : V} (hR : R ∈ M)
    {x : A} (hx : x ∈ Trace M A) {u v : ℕ → ℕ}
    (gr : Graph G R x u) (hv : Reads G (leastRow D R x) v) : u = v := by
  funext n
  obtain ⟨p,hp,w⟩ := hv n
  rcases w with ⟨a,_⟩|⟨_,no⟩
  · exact (gr n _).mp (on_holds g c hR (pair_in g hx (pair_in g (nat _) (nat _))) hp a)
  obtain ⟨q,hq,t⟩ := (gr n _).mpr rfl
  obtain ⟨r,_,a,b⟩ := g.generic.directed _ hp _ hq
  exact False.elim (no ⟨u n,r,a,q,b,t⟩)

def AllFamilies (D : Book) (M : Set V) (G : Set P) :=
  ∀ R ∈ M, ∃ i ∈ Trace M I, ∃ v, Reads G (genericName D i) v ∧
    ∀ x ∈ Trace M A, ∀ u, Graph G R x u → printedEventuallyDominated u v

theorem all_families (g : Ground D M G) (c : ClosedUnder M (rawRule D))
    (nat : ∀ n, encode ℕ n ∈ M) (t : BoundedTrace D M G) : AllFamilies D M G := by
  intro R hR
  have h := c [R] (by simp [elem,hR])
  obtain ⟨i,hi,v,hv,e⟩ := t.2 (leastRow D R) (h (Or.inl rfl))
  refine ⟨i,hi,v,hv,?_⟩
  intro x hx u hu
  obtain ⟨w,hw,_⟩ := t.1 _ (e x hx).1
  rw [raw_evaluation g c nat hR hx hu hw]
  exact (e x hx).2 w hw

def AllSubsets (M : Set V) (G : Set P) :=
  ∀ n : ℕ, ∃ C ∈ M, ∀ R ∈ M, ∃ j ∈ Trace M (H n), ∀ x ∈ Trace M (L n),
    Holds G R (encode _ x) ↔ ∃ p ∈ G, encode P p ∈ lookup C j x

theorem all_subsets (g : Ground D M G) (c : ClosedUnder M (rawRule D))
    (t : PowerTrace D M G) : AllSubsets M G := by
  intro n
  obtain ⟨C,hC,b⟩ := (t n).2
  refine ⟨C,hC,?_⟩
  intro R hR
  have h := c [R] (by simp [elem,hR])
  obtain ⟨j,hj,e⟩ := b (bit D R n) (h (Or.inr (Or.inr ⟨n,rfl⟩)))
  refine ⟨j,hj,fun x hx => ?_⟩
  rw [← e x hx]
  constructor
  · rintro ⟨p,hp,a⟩
    exact ⟨p,hp,Or.inl ⟨rfl,p,refl ..,a⟩⟩
  · rintro ⟨p,hp,⟨_,a⟩|⟨e',_⟩⟩
    · exact on_holds g c hR hx hp a
    · cases e'

end
end InvariantsUniversality.FixedMoving.Iteration
