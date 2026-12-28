import NativeOrders1634

/-! A product filter and its two projections meet all ground dense sets
and all the decision and failure tests of the public name interpretation.
The same descending sequence generates the three filters. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Native
open IU16410 (ZFCModel Formula Sets CountableModel push)
open IU11121.Forcing

variable {V : ZFCModel.{0}} {P Q : Poset V}

def trail (P : Poset V) (f : Nat → V.obj) : Set V.obj := {p | ∃ n, Refines P (f n) p}

theorem generic_trail {f : Nat → V.obj} (h : ∀ n, Refines P (f (n+1)) (f n))
    (meet : ∀ i : Query V.toSets, ∃ n, DecidesAt P (test P i) (f n)) :
    Generic P (trail P f) := by
  have step (n) := (h n).2.1
  have hit (n) : f n ∈ trail P f := ⟨n,self (step n)⟩
  have mono {n m} (w : n ≤ m) : Refines P (f m) (f n) := by
    induction w with
    | refl => exact self (step n)
    | step _ ih => exact (h _).trans ih
  have decide (s : Nat → V.obj) (a : Formula) :
      (∃ p ∈ trail P f, DecidesAt P (Forces P s a) p) ∧
      (∃ p ∈ trail P f, DecidesAt P (Bad P s a) p) := by
    let u : Param V.toSets := ⟨a,fun i => s i.val⟩
    have e : IU11121.Hull.Agree (IU11121.Hull.width a) s (pad u) := by
      intro i hi
      simp only [pad,u,dite_eq_left hi]
    have eq : Bad P s a = Bad P (pad u) a := by
      funext p
      apply propext
      exact exists_congr fun x => by rw [finite P a _ _ (IU11121.Hull.extend e x)]
    obtain ⟨i,ri⟩ := meet (.inr (true,u))
    obtain ⟨j,rj⟩ := meet (.inr (false,u))
    rw [finite P a _ _ e,eq]
    exact ⟨⟨_,hit i,ri⟩,⟨_,hit j,rj⟩⟩
  refine ⟨⟨_,hit 0⟩,?_,?_,?_,?_,fun s a => (decide s a).1,fun s a => (decide s a).2⟩
  · rintro _ ⟨n,w⟩
    exact w.2.1
  · rintro _ ⟨n,w⟩ _ t
    exact ⟨n,w.trans t⟩
  · rintro _ ⟨n,w⟩ _ ⟨m,z⟩
    exact ⟨_,hit (max n m),(mono (Nat.le_max_left _ _)).trans w,(mono (Nat.le_max_right _ _)).trans z⟩
  · intro d
    obtain ⟨i,r⟩ := meet (.inl d)
    exact ⟨_,hit i,r⟩

abbrev Cond (P : Poset V) := {x // P.valid x}

theorem choose_step (p : Cond P) (a : Query V.toSets) :
    ∃ q : Cond P, Refines P q.val p.val ∧ DecidesAt P (test P a) q.val := by
  by_cases e : ∃ q, Refines P q p.val ∧ test P a q
  · obtain ⟨q,u,h⟩ := e
    exact ⟨⟨q,u.1⟩,u,.inl h⟩
  · exact ⟨p,self p.property,.inr fun q h k => e ⟨q,h,k⟩⟩

abbrev Box (P Q : Poset V) := Cond P × Cond Q
def packed (r : Box P Q) := V.ordered r.1.val r.2.val

inductive Request (X : Type) where
  | first (a : X)
  | second (a : X)
  | both (a : X)
  deriving Countable

abbrev Task (V : ZFCModel.{0}) := Request (Query V.toSets)

def wins (r : Box P Q) : Task V → Prop
  | .first a => DecidesAt P (test P a) r.1.val
  | .second a => DecidesAt Q (test Q a) r.2.val
  | .both a => DecidesAt (pairOrder V P Q) (test (pairOrder V P Q) a) (packed r)

theorem play (r : Box P Q) (a : Task V) :
    ∃ u : Box P Q, Refines (pairOrder V P Q) (packed u) (packed r) ∧ wins u a := by
  cases a with
  | first i =>
    obtain ⟨x,h,g⟩ := choose_step r.1 i
    exact ⟨(x,r.2),pair_refines.mpr ⟨h,self r.2.property⟩,g⟩
  | second i =>
    obtain ⟨y,h,g⟩ := choose_step r.2 i
    exact ⟨(r.1,y),pair_refines.mpr ⟨self r.1.property,h⟩,g⟩
  | both i =>
    let t : Cond (pairOrder V P Q) := ⟨packed r,pair_valid.mpr ⟨r.1.property,r.2.property⟩⟩
    obtain ⟨⟨z,⟨x,y,h,k,rfl⟩⟩,le,g⟩ := choose_step t i
    exact ⟨(⟨x,h⟩,⟨y,k⟩),le,g⟩

structure Synced (P Q : Poset V) where
  F : Set V.obj
  G : Set V.obj
  J : Set V.obj
  left : Generic P F
  right : Generic Q G
  full : Generic (pairOrder V P Q) J
  factor : ∀ p q, V.ordered p q ∈ J ↔ p ∈ F ∧ q ∈ G

theorem synchronized_filters (n : CountableModel V) (p : Cond P) (q : Cond Q) :
    ∃ u : Synced P Q, V.ordered p.val q.val ∈ u.J := by
  let : Nonempty V.obj := ⟨V.empty⟩
  let : Countable V.obj := countable_iff_exists_surjective.mpr n
  let : Nonempty (Task V) := ⟨.first (.inl V.empty)⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (Task V)
  let a : Nat → Box P Q := Nat.rec (motive:=fun _ => Box P Q) (p,q)
    (fun i t => (play t (e i)).choose)
  let f := fun i => (a i).1.val
  let g := fun i => (a i).2.val
  let z := fun i => packed (a i)
  have d (i) : Refines (pairOrder V P Q) (z (i+1)) (z i) := (play (a i) (e i)).choose_spec.1
  have total (j : Task V) : ∃ i, wins (a i) j := by
    obtain ⟨i,rfl⟩ := he j
    exact ⟨i+1,(play (a i) (e i)).choose_spec.2⟩
  have l : Generic P (trail P f) := generic_trail
    (fun i => (pair_refines.mp (d i)).1) (fun j => total (.first j))
  have r : Generic Q (trail Q g) := generic_trail
    (fun i => (pair_refines.mp (d i)).2) (fun j => total (.second j))
  have b := generic_trail d (fun j => total (.both j))
  have mono {i j : Nat} (h : i ≤ j) : Refines (pairOrder V P Q) (z j) (z i) := by
    induction h with
    | refl => exact self (d i).2.1
    | step _ ih => exact (d _).trans ih
  refine ⟨⟨_,_,_,l,r,b,?_⟩,0,self (d 0).2.1⟩
  intro x y
  constructor
  · rintro ⟨i,h⟩
    exact ⟨⟨i,(pair_refines.mp h).1⟩,⟨i,(pair_refines.mp h).2⟩⟩
  · rintro ⟨⟨i,h⟩,⟨j,k⟩⟩
    exact ⟨max i j,pair_refines.mpr
      ⟨(pair_refines.mp (mono (Nat.le_max_left _ _))).1.trans h,
       (pair_refines.mp (mono (Nat.le_max_right _ _))).2.trans k⟩⟩

end IU1634.Native
