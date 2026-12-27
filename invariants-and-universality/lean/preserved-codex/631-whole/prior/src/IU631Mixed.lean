import IU631Positive

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ M} {b : Tag κ → ℕ} {w : U}

structure Chart where
  slot : Fin 3 → ℕ × Bool
  mark : Option ℕ
  double : ∀ j, (j,false) ∈ Set.range slot → (j,true) ∈ Set.range slot → mark = some j

instance : Countable Chart := by
  apply Function.Injective.countable (f:=fun p : Chart => (p.slot,p.mark))
  rintro ⟨a,b,_⟩ ⟨c,d,_⟩ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

abbrev Slots (p : Chart) := ↥(Set.range p.slot)
def Chart.atPos (p : Chart) (i : Fin 3) : Slots p := ⟨p.slot i,i,rfl⟩

def Mixed (r : Fin 3 → ℕ) := ¬ ∀ i, r i = r 0

theorem pairOnly {r : Fin 3 → ℕ} (m : Mixed r) {a b i j : Fin 3}
    (ab : a ≠ b) (e : r a = r b) (ij : i ≠ j) (f : r i = r j) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  by_contra h
  have over : i = a ∨ i = b ∨ j = a ∨ j = b := by omega
  have ei : r i = r a := by rcases over with k|k|k|k <;> grind
  have all (k : Fin 3) : r k = r a := by
    have : k = a ∨ k = b ∨ k = i ∨ k = j := by omega
    rcases this with l|l|l|l <;> grind
  exact m (fun k => (all k).trans (all 0).symm)

theorem arrange (r : Fin 3 → ℕ) (m : Mixed r) (x : Fin 3 → RealM M) :
    ∃ (p : Chart) (y : Bool → ℕ → RealM M),
      (∀ i, (p.slot i).1 = r i) ∧
      (∀ i, q (y (p.slot i).2 (r i)) = q (x i)) ∧
      (∀ j, p.mark = some j → ¬ E0 (y false j).val (y true j).val) := by
  let base (j : ℕ) := if h : ∃ i, r i = j then x h.choose else x 0
  by_cases split : ∃ a b, r a = r b ∧ q (x a) ≠ q (x b)
  · obtain ⟨a,b,e,ne⟩ := split
    have ab : a ≠ b := fun h => ne (by rw [h])
    let slot := fun i => (r i,decide (i = b))
    let p : Chart := ⟨slot,some (r a),by
      rintro j _ ⟨k,u⟩
      obtain ⟨u,v⟩ := Prod.mk.inj u
      have kb := of_decide_eq_true v
      exact congrArg some (e.trans (kb ▸ u))⟩
    let y := fun (c : Bool) (j : ℕ) => if c then x b else if j = r a then x a else base j
    refine ⟨p,y,fun _ => rfl,?_,?_⟩
    · intro i
      by_cases k : i = b
      · simp [p,slot,k,y]
      by_cases u : r i = r a
      · have ia : i = a := by
          by_contra v
          rcases pairOnly m ab e v u with h|h <;> grind
        simp [p,slot,y,ia,ab]
      · have ex : ∃ j, r j = r i := ⟨i,rfl⟩
        have eq : ex.choose = i := by
          by_contra v
          rcases pairOnly m ab e v ex.choose_spec with h|h <;> grind
        simp [p,slot,y,k,u,base,eq]
    · intro j hj
      have k : r a = j := Option.some.inj hj
      subst j
      simpa [y] using (mt (q_eq _ _).mpr ne)
  · let p : Chart := ⟨fun i => (r i,false),none,by rintro j _ ⟨_,e⟩; cases e⟩
    refine ⟨p,fun _ => base,fun _ => rfl,?_,fun _ e => by cases e⟩
    intro i
    have ex : ∃ j, r j = r i := ⟨i,rfl⟩
    change q (base (r i)) = _
    rw [show base (r i) = x ex.choose from dite_eq_left ex]
    exact Classical.byContradiction fun h => split ⟨_,i,ex.choose_spec,h⟩

/-- Actual rows of real functions. A continuous function on ambient Cantor space alone
does not give the graph field. -/
structure RowsIn (Z : TransitiveZF M) where
  row : ℕ → RealM M → RealM M
  graphIn : V ((N Z).prod (C Z)) (fun a => (C Z).c (row a.1 a.2))
  red : ∀ j x y, E0 (row j x).val (row j y).val ↔ E0 x.val y.val

namespace RowsIn
variable (R : RowsIn Z)

def lift (j : ℕ) (u : QuotM M) : QuotM M :=
  q (R.row j ((q_onto M u).choose))

theorem rep (j : ℕ) (x : RealM M) : R.lift j (q x) = q (R.row j x) :=
  (q_eq _ _).mpr ((R.red _ _ _).mpr ((q_eq _ _).mp (q_onto M (q x)).choose_spec))

theorem inj (j : ℕ) : Function.Injective (R.lift j) := by
  intro a b
  obtain ⟨x,rfl⟩ := q_onto M a
  obtain ⟨y,rfl⟩ := q_onto M b
  rw [R.rep,R.rep,q_eq,q_eq,R.red]
  exact id

theorem liftV : V ((N Z).prod (Q Z)) (fun a => (Q Z).c (R.lift a.1 a.2)) := by
  let I := (N Z).prod (Q Z)
  let T := I.prod (Q Z)
  let G := T.prod (C Z)
  apply V.of_def (A:=I) (r:=fun a => R.lift a.1 a.2) (Q Z)
  have x := V.snd T (C Z)
  have eq := (((V.snd (N Z) (Q Z)).up (Q Z)).up (C Z)).eq
    ((clsV Z).comp (r:=Prod.snd) x)
  have rv := R.graphIn.comp (B:=G) (r:=fun a => (a.1.1.1,a.2))
    ((((V.fst (N Z) (Q Z)).up (Q Z)).up (C Z)).pairing x)
  have out := ((V.snd I (Q Z)).up (C Z)).eq
    ((clsV Z).comp (B:=G) (r:=fun a => R.row a.1.1.1 a.2) rv)
  apply (D.some (A:=T) (C Z) (eq.and out)).congr
  rintro ⟨⟨j,u⟩,v⟩
  change (∃ x, (Q Z).c u = (Q Z).c (q x) ∧ (Q Z).c v = (Q Z).c (q (R.row j x))) ↔
    (Q Z).c v = (Q Z).c (R.lift j u)
  constructor
  · rintro ⟨x,e,f⟩
    rwa [qi Z e,R.rep]
  · intro e
    obtain ⟨x,rfl⟩ := q_onto M u
    exact ⟨x,rfl,by rwa [R.rep] at e⟩

def image (b : Tag κ → ℕ) (S : Set (Tag κ)) : Set (QuotM M × Tag κ) :=
  {a | a.2 ∈ S ∧ ∃ x, R.lift (b a.2) x = a.1}

theorem full (hb : Num (K Z h) b) {S : Set (Tag κ)} (hs : Full (K Z h) S) :
    Full (X Z h) (R.image b S) := by
  obtain ⟨e,ev,ei,rfl⟩ := hs
  let f := fun a : QuotM M × Tag κ => (R.lift (b (e a.2)) a.1,e a.2)
  refine ⟨f,?_,?_,?_⟩
  · have v := ev.comp (r:=Prod.snd) (V.snd (Q Z) (K Z h))
    have j := hb.comp (B:=X Z h) (f:=fun a => e a.2) v
    exact (R.liftV.comp (B:=X Z h) (r:=fun a => (b (e a.2),a.1))
      (j.v.pairing (V.fst _ _))).pairing v
  · rintro ⟨x,s⟩ ⟨y,t⟩ l
    have k : s = t := ei (Prod.mk.inj l).2
    subst t
    exact Prod.ext (R.inj _ (Prod.mk.inj l).1) rfl
  · ext a
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨_,rfl⟩,_,rfl⟩
    · rcases a with ⟨x,s⟩
      rintro ⟨⟨t,ht⟩,u,hu⟩
      change e t = s at ht
      subst s
      exact ⟨(u,t),Prod.ext hu rfl⟩
end RowsIn
end IU631
