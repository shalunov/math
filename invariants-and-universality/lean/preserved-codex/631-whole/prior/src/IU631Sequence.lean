import IU631Retain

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

theorem leastV {p : α → Tag κ → Prop} (ne : ∀ a, ∃ y, p a y)
    (dp : D (A.prod (K Z h)) (fun a => p a.1 a.2)) :
    V A (fun a => (K Z h).c (wellFounded_lt.min {y | p a y} (ne a))) := by
  let B := K Z h
  let E := A.prod B
  apply V.of_def (A:=A) (r:=fun a => wellFounded_lt.min {y | p a y} (ne a)) B
  have dv := dp.comp (B:=E.prod B) (r:=fun a => (a.1.1,a.2))
    (((V.fst A B).up B).pairing (V.snd E B))
  have lt : D (E.prod B) (fun a => a.2 < a.1.2) :=
    ((V.snd E B).mem ((V.snd A B).up B)).congr fun _ => Ordinal.toZFSet_mem_toZFSet_iff
  apply (dp.and (D.each (A:=E) B (dv.imp lt.not))).congr
  rintro ⟨a,y⟩
  let m := wellFounded_lt.min {y | p a y} (ne a)
  have pm : p a m := wellFounded_lt.min_mem _ _
  have lm (x) (hx : p a x) : ¬x < m := wellFounded_lt.not_lt_min _ hx
  change (p a y ∧ ∀ x, p a x → ¬ x < y) ↔ B.c y = B.c m
  rw [(ki Z h).eq_iff]
  exact ⟨fun e => le_antisymm (le_of_not_gt (e.2 m pm)) (le_of_not_gt (lm y e.1)),
    by rintro rfl; exact ⟨pm,lm⟩⟩

theorem sequence {T : Set (Tag κ)} (dt : D (K Z h) (fun y => y ∈ T))
    (inf : T.Infinite) :
    ∃ u : ℕ → Tag κ, V (N Z) (fun i => (K Z h).c (u i)) ∧
      Function.Injective u ∧ ∀ i, u i ∈ T := by
  let B := K Z h
  let G := B.prod B
  let p := fun (x y : Tag κ) => y ∈ T ∧ ((∃ z ∈ T, x < z) → x < y)
  have ne (x) : ∃ y, p x y := by
    by_cases e : ∃ z ∈ T, x < z
    · obtain ⟨z,hz,l⟩ := e
      exact ⟨z,hz,fun _ => l⟩
    · obtain ⟨z,hz⟩ := inf.nonempty
      exact ⟨z,hz,fun a => (e a).elim⟩
  let a := wellFounded_lt.min T inf.nonempty
  let step := fun x => wellFounded_lt.min {y | p x y} (ne x)
  have dp : D G (fun x => p x.1 x.2) := by
    have d := dt.comp (r:=Prod.snd) (V.snd B B)
    have lt : D G (fun x => x.1 < x.2) :=
      ((V.fst B B).mem (V.snd B B)).congr fun _ => Ordinal.toZFSet_mem_toZFSet_iff
    exact d.and (((D.some (A:=B) B (d.and lt)).up B).imp lt)
  have sv : V B (fun x => B.c (step x)) := leastV (p:=p) ne dp
  let u : ℕ → Tag κ := Nat.rec a (fun _ => step)
  have mem (i) : u i ∈ T := by
    cases i with
    | zero => exact wellFounded_lt.min_mem T inf.nonempty
    | succ j => exact (show p (u j) (step (u j)) from wellFounded_lt.min_mem _ (ne (u j))).1
  have cover (i) : ∀ y ∈ T, y ≤ u i → ∃ j ≤ i, u j = y := by
    induction i with
    | zero =>
      intro y hy e
      exact ⟨0,le_rfl,le_antisymm (le_of_not_gt (wellFounded_lt.not_lt_min T hy)) e⟩
    | succ n ih =>
      intro y hy e
      rcases le_or_gt y (u n) with l|l
      · obtain ⟨j,hj,ej⟩ := ih y hy l
        exact ⟨j,hj.trans (Nat.le_succ _),ej⟩
      · have py : p (u n) y := ⟨hy,fun _ => l⟩
        have k : ¬ y < step (u n) := wellFounded_lt.not_lt_min {z | p (u n) z} (x:=y) py
        exact ⟨_,le_rfl,le_antisymm (le_of_not_gt k) e⟩
  have mono : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro i
    obtain ⟨y,hy,ny⟩ := inf.exists_notMem_finset ((Finset.range (i+1)).image u)
    have e : u i < y := by
      apply lt_of_not_ge
      intro le
      obtain ⟨j,hj,ej⟩ := cover i y hy le
      exact ny (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),ej⟩)
    exact (show p (u i) (step (u i)) from wellFounded_lt.min_mem _ (ne (u i))).2 ⟨y,hy,e⟩
  refine ⟨u,?_,mono.injective,mem⟩
  exact V.iter B (ki Z h) (b:=fun _ => a) (s:=fun _ _ => step)
    (n:=id) (A:=N Z) (V.self (N Z)) (V.const (B.mem a))
    (sv.comp (r:=Prod.snd) (V.snd _ B))

end IU631
