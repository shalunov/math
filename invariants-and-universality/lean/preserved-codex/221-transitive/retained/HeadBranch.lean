import HeadPatterns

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

def least (P : ℕ → Prop) : ℕ := if h : ∃ n, P n then Nat.find h else 0

theorem least_spec {P : ℕ → Prop} (h : ∃ n, P n) : P (least P) := by
  rw [least,dite_eq_left h]
  exact Nat.find_spec h

theorem codedLeast {p : α → ℕ → Prop}
    (hp : D (T.prod (N Z)) (fun t => p t.1 t.2)) :
    Num T (fun a => least (p a)) := by
  apply Num.of_def
  let S := T.prod (N Z)
  have v := hp.comp (B:=S.prod (N Z)) (r:=fun q => (q.1.1,q.2))
    (((V.fst T (N Z)).up (N Z)).pairing (V.snd S (N Z)))
  have h := hp.and (D.each (N Z) (v.imp (((Num.last T).up _).le (Num.last S))))
  have d := ((D.some (N Z) hp).not.up (N Z)).and ((Num.last T).eq (Num.const 0))
  apply (h.or d).congr
  rintro ⟨a,j⟩
  change ((p a j ∧ ∀ n, p a n → j ≤ n) ∨ (¬∃ n, p a n) ∧ j = 0) ↔ j = least (p a)
  by_cases ex : ∃ n, p a n
  · rw [least,dite_eq_left ex]
    constructor
    · rintro (⟨hj,m⟩|⟨ne,_⟩)
      · exact le_antisymm (m _ (Nat.find_spec ex)) (Nat.find_min' ex hj)
      · exact (ne ex).elim
    · rintro rfl
      exact .inl ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
  · rw [least,dite_eq_right ex]
    exact ⟨fun h => h.elim (fun t => (ex ⟨_,t.1⟩).elim) And.right,fun h => .inr ⟨ex,h⟩⟩

/-- Recursively form the actual internal sequence by least witness at every stage. -/
theorem branch (P : ℕ → Prop) (b : ℕ) (hb : P b) (step : ℕ → ℕ → ℕ → Prop)
    (hd : D (((N Z).prod (N Z)).prod (N Z)) (fun p => step p.1.1 p.1.2 p.2))
    (go : ∀ n i, P i → ∃ j, step n i j) (ok : ∀ n i j, step n i j → P j) :
    ∃ c : ℕ → ℕ, Num (N Z) c ∧ (∀ n, P (c n)) ∧ ∀ n, step n (c n) (c (n+1)) := by
  let t (n i : ℕ) := least (step n i)
  let c := Nat.rec (motive:=fun _ => ℕ) b t
  have u := codedLeast (p:=fun x : ℕ × ℕ => step x.1 x.2) hd
  have v : Num (N Z) id := V.self (N Z)
  have hc : Num (N Z) c := Num.iter (s:=fun _ n i => t n i) v (Num.const b)
    (u.comp (f:=fun p : (ℕ × ℕ) × ℕ => (p.1.2,p.2))
      ((((Num.last (N Z)).up (N Z)).v).pairing (Num.last _).v))
  have inv (n : ℕ) : P (c n) := by
    induction n with
    | zero => exact hb
    | succ n ih => exact ok n (c n) _ (least_spec (go n _ ih))
  exact ⟨c,hc,inv,fun n => least_spec (go n _ (inv n))⟩

theorem limit_point (e : Numbering A) {c : ℕ → ℕ} (hc : Num (N Z) c)
    (he : ∀ n, Extends e (c n) (c (n+1))) :
    ∃ r : Samples A, ∀ n, arr r ∈ cylinder e (lengthAt (c n)) (pt e (c n)) := by
  have grow : StrictMono (fun n => lengthAt (c n)) :=
    strictMono_nat_of_lt_succ fun n => (he n).1
  have ext (m n : ℕ) (h : m ≤ n) :
      arr (pt e (c n)) ∈ cylinder e (lengthAt (c m)) (pt e (c m)) := by
    induction h with
    | refl => exact fun _ _ _ _ => rfl
    | @step n h ih => exact through (grow.monotone h) ih (he n).2
  let v (i : I) (j : ℕ) := e.num i + j + 1
  let x (i : I) (j : ℕ) := arr (pt e (c (v i j))) i j
  let P := (N Z).prod A.toBox
  let Q := P.prod (N Z)
  have ni := (e.code.comp (f:=Prod.snd) (V.snd (N Z) A.toBox)).up (N Z)
  have nj := Num.last P
  have na := (ni.add nj).succ
  have ns := hc.comp (f:=fun t : (ℕ × I) × ℕ => v t.1.2 t.2) na.v
  have bit := testCode ns.right (ni.pair nj)
  have coded : D Q (fun t => x t.1.2 t.2 = true) := by
    apply bit.congr
    intro t
    simp only [x,pt,centre,(patches e).choose_spec.2,patch,v]
  obtain ⟨r,_,hr⟩ := makeSamples (T:=N Z) A (fun _ => x) coded
  refine ⟨r 0,fun n => ?_⟩
  rw [hr]
  intro i hi j hj
  have hi' : e.num i < lengthAt (c (v i j)) :=
    lt_of_lt_of_le (show e.num i < v i j by unfold v; omega) (grow.id_le _)
  have hj' : j < lengthAt (c (v i j)) :=
    lt_of_lt_of_le (show j < v i j by unfold v; omega) (grow.id_le _)
  rcases le_total n (v i j) with h|h
  · exact ext _ _ h _ hi _ hj
  · exact (ext _ _ h _ hi' _ hj').symm

end InternalRHead
