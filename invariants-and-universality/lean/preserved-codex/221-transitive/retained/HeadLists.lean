import HeadSplice

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
variable {S : Setoid (R M)} {hS : Internal Z S}

def naturals (Z : TransitiveZF M) : SortM Z ℕ := ⟨N Z,IU1082.nat_injective⟩

/-- Each fibre separately admits an M-coded injection into omega.
There is no uniform choice of the injections. -/
def CountableClasses (Z : TransitiveZF M) (S : Setoid (R M)) :=
  ∀ q : Quotient S, ∃ b : MapM (reals Z) (naturals Z),
    ∀ r s : R M, Quotient.mk S r = q → Quotient.mk S s = q → b r = b s → r = s

abbrev Listing (Z : TransitiveZF M) := Samples (naturals Z)

def Lists (S : Setoid (R M)) (q : Quotient S) (u : Listing Z) :=
  ∀ y : R M, (∃ n, u n = y) ↔ IU1082.real y.val ∈ cell S q

theorem codedList {q : α → Quotient S} {u : α → Listing Z}
    (hq : V T (fun t => cell S (q t))) (hu : V T (fun t => (maps (naturals Z) (reals Z)).c (u t))) :
    D T (fun t => Lists S (q t) (u t)) := by
  let B := (reals Z).toBox
  let P := T.prod B
  have y := V.snd T B
  have z := evalM (A:=naturals Z) (B:=reals Z) (T:=P.prod (N Z))
    (f:=fun t => u t.1.1) (x:=Prod.snd) ((hu.up B).up (N Z)) (V.snd P (N Z))
  have a := D.some (N Z) (z.eq (y.up (N Z)))
  apply (D.each B (a.iff (y.mem (hq.up B)))).congr
  intro t
  apply forall_congr'
  intro r
  exact iff_congr (exists_congr fun _ => (reals Z).inj.eq_iff) Iff.rfl

/-- Construct an enumeration inside M, padding by a member of this
particular class. No ordering is asserted across different classes. -/
theorem classList (hS : Internal Z S) (cnt : CountableClasses Z S) (q : Quotient S) :
    ∃ u : Listing Z, Lists S q u := by
  obtain ⟨b,hb⟩ := cnt q
  obtain ⟨y,hy⟩ := Quotient.mk_surjective q
  let p := fun r : R M => Quotient.mk S r = q
  have hp : D (reals Z).toBox p :=
    ((V.self (reals Z).toBox).mem (V.const ((classes hS).toBox.mem q))).congr
      fun r => cell_iff r
  let g (n : ℕ) :=
    if h : ∃ r, p r ∧ b r = n then h.choose else y
  have val (n : ℕ) : p (g n) := by
    unfold g
    split
    · next h => exact h.choose_spec.1
    · exact hy
  have hg (r : R M) (hr : p r) : g (b r) = r := by
    have h : ∃ s, p s ∧ b s = b r := ⟨r,hr,rfl⟩
    simp only [g,dite_eq_left h]
    exact hb _ _ h.choose_spec.1 hr h.choose_spec.2
  let B := (reals Z).toBox
  have n := V.fst (N Z) B
  have hit := (hp.comp (r:=Prod.snd) (V.snd (N Z) B)).and
    ((b.coded.comp (r:=Prod.snd) (V.snd (N Z) B)).eq n)
  have d : D ((N Z).prod B) (fun t => p t.2 ∧ b t.2 = t.1) :=
    hit.congr fun _ => and_congr Iff.rfl IU1082.nat_injective.eq_iff
  have miss := ((D.some B d).not.up B).and ((V.snd (N Z) B).eq (V.const y.property))
  have vg : V (N Z) (fun n => B.c (g n)) := by
    apply V.of_def (r:=g) B
    apply (d.or miss).congr
    rintro ⟨k,r⟩
    change ((p r ∧ b r = k) ∨ (¬∃ s, p s ∧ b s = k) ∧ B.c r = B.c y) ↔ B.c r = B.c (g k)
    simp only [B,(reals Z).inj.eq_iff]
    constructor
    · rintro (⟨hr,rfl⟩|⟨hn,he⟩)
      · exact (hg _ hr).symm
      · simp only [g,dite_eq_right hn]
        exact he
    · rintro rfl
      by_cases h : ∃ s, p s ∧ b s = k
      · left
        simp only [g,dite_eq_left h]
        exact h.choose_spec
      · right
        exact ⟨h,by simp only [g,dite_eq_right h]⟩
  refine ⟨⟨g,vg⟩,fun t => ?_⟩
  rw [cell_iff]
  exact ⟨by rintro ⟨j,rfl⟩; exact val j,fun ht => ⟨b t,hg t ht⟩⟩

def listsFor (a : Samples A) (f : Output A hS) (r : Samples A) (u : Listing Z) :=
  Lists S (f (draw a r)) u

theorem totalLists (a : Samples A) (f : Output A hS) (cnt : CountableClasses Z S) :
    ∀ r : Samples A, ∃ u : Listing Z, listsFor a f r u :=
  fun _ => classList hS cnt _

theorem listRelation (a : Samples A) (f : Output A hS) :
    D ((maps A (reals Z)).toBox.prod (maps (naturals Z) (reals Z)).toBox)
      (fun t => listsFor a f t.1 t.2) := by
  let U := (maps (naturals Z) (reals Z)).toBox
  exact codedList (q:=fun t : Samples A × Listing Z => f (draw a t.1)) (u:=Prod.snd)
    ((f.coded.comp (r:=draw a) (codedDraw a)).up U) (V.snd _ _)

end InternalRHead
