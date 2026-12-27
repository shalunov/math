import IU631Read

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

variable {J f : U}

def First (b : Tag κ → ℕ) (s : Fin n → Tag κ) (i : Fin 3 → Fin n) :=
  Good b s i ∧ ∀ j, Good b s j →
    Fintype.equivFin (Fin 3 → Fin n) i ≤ Fintype.equivFin (Fin 3 → Fin n) j

theorem firstExists {s : Fin n → Tag κ} (hs : H b s) : ∃ i, First b s i := by
  let T := Finset.univ.filter (Good b s)
  have t (j) : j ∈ T ↔ Good b s j := by simp [T]
  obtain ⟨a,ha⟩ := hs.2
  obtain ⟨i,hi,r⟩ := T.exists_min_image (Fintype.equivFin _) ⟨a,(t _).mpr ha⟩
  exact ⟨i,(t _).mp hi,fun j hj => r j ((t j).mpr hj)⟩

theorem firstUnique {s : Fin n → Tag κ} {i j : Fin 3 → Fin n}
    (a : First b s i) (d : First b s j) : i = j :=
  (Fintype.equivFin _).injective (le_antisymm (a.2 j d.1) (d.2 i a.1))

theorem firstD (hb : Num (K Z h) b) {s : α → Fin n → Tag κ}
    (hs : ∀ i, V A (fun x => (K Z h).c (s x i))) (i : Fin 3 → Fin n) :
    D A (fun x => First b (s x) i) := by
  apply (goodD hb hs i).and
  apply everyF
  intro j
  exact (goodD hb hs j).imp (fixed _ _)

def join (r : Fin n → QuotM M) (s : Fin n → Tag κ) (i : Fin n) := (r i,s i)

theorem joinInj {s : Fin n → Tag κ} (hs : StrictMono s) (r : Fin n → QuotM M) :
    Function.Injective (join r s) :=
  fun _ _ e => hs.injective (congrArg Prod.snd e)

theorem alignment {s t : Fin n → Tag κ} {r u : Fin n → QuotM M}
    (hs : StrictMono s) (ht : StrictMono t)
    (e : bag (X Z h) (join r s) = bag (X Z h) (join u t)) :
    s = t ∧ r = u := by
  have e1 := sameBag (xi Z h) e
  have e2 := sameBag (xi Z h) e.symm
  have est : s = t := by
    apply (hs.range_inj_of_wellFoundedLT ht).mp
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := e1 i
      exact ⟨j,(Prod.mk.inj hj).2.symm⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := e2 i
      exact ⟨j,(Prod.mk.inj hj).2.symm⟩
  subst t
  refine ⟨rfl,funext fun i => ?_⟩
  obtain ⟨j,hj⟩ := e1 i
  have eij : i = j := hs.injective (Prod.mk.inj hj).2
  subst j
  exact (Prod.mk.inj hj).1

def Recipe (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) (b : Tag κ → ℕ) (J f : U)
    (t : Fin n → QuotM M × Tag κ) (y : QuotM M × Tag κ) :=
  ∃ (s : Fin n → Tag κ) (r : Fin n → QuotM M) (i : Fin 3 → Fin n),
    H b s ∧ First b s i ∧ bag (X Z h) t = bag (X Z h) (join r s) ∧
    Function.Injective (r ∘ i) ∧
    ∃ x, edge J (bag (Q Z) (r ∘ i)) (((Q Z).prod (C Z)).c (y.1,x)) ∧
      edge f (TestCode Z h (x,s)) ((K Z h).c y.2)

theorem recipeD (n : ℕ) (hb : Num (K Z h) b) (hj : J ∈ M) (hf : f ∈ M) :
    D ((vec (X Z h) n).prod (X Z h)) (fun a => Recipe Z h b J f a.1 a.2) := by
  let P := X Z h
  let T := vec P n
  let L := T.prod P
  let S := vec (K Z h) n
  let R := vec (Q Z) n
  let E := L.prod S
  let G := E.prod R
  apply D.ex S
  apply D.ex R
  apply anyF
  intro i
  have sv (j : Fin n) : V G (fun a => (K Z h).c (a.1.2 j)) :=
    ((entry (K Z h) j).comp (r:=Prod.snd) (V.snd L S)).up R
  have rv (j : Fin n) : V G (fun a => (Q Z).c (a.2 j)) :=
    (entry (Q Z) j).comp (r:=Prod.snd) (V.snd E R)
  apply (hd (A:=G) (n:=n) (s:=fun a => a.1.2) hb sv).and
  apply (firstD (A:=G) (n:=n) (s:=fun a => a.1.2) hb sv i).and
  have v := ((bagV P n).up P).up S
  have t : V G (fun a => bag P (join a.2 a.1.2)) :=
    finiteRange P (A:=G) (g:=fun a => join a.2 a.1.2) (fun j => (rv j).pairing (sv j))
  apply ((v.up R).eq t).and
  have u : V G (fun a => graph (Q Z) (a.2 ∘ i)) :=
    pack (Q Z) (A:=G) (f:=fun a => a.2 ∘ i) (fun j => rv (i j))
  apply ((injD _ (qi Z) 3).comp (B:=G) (r:=fun a => a.2 ∘ i) u).and
  apply D.ex (C Z)
  have y := ((V.fst (Q Z) (K Z h)).comp (r:=Prod.snd) (V.snd T P)).up S
  have z := ((V.snd (Q Z) (K Z h)).comp (r:=Prod.snd) (V.snd T P)).up S
  have br := (bagV (Q Z) 3).comp (B:=G) (r:=fun a => a.2 ∘ i) u
  have bs := ((bagV (K Z h) n).comp (r:=Prod.snd) (V.snd L S)).up R
  have c := V.snd G (C Z)
  exact (edgeD hj (br.up (C Z)) (((y.up R).up (C Z)).pairing c)).and
    (edgeD hf (c.pairing (bs.up (C Z))) ((z.up R).up (C Z)))

def Ternary (Z : TransitiveZF M) (J : U) :=
  MapOn M (fun r : Fin 3 → QuotM M => Function.Injective r) (bag (Q Z))
    ((Q Z).prod (C Z)).c J ∧
  ∀ S, Full (Q Z) S → ∀ y, ∃ r : Fin 3 → QuotM M, Function.Injective r ∧
    (∀ i, r i ∈ S) ∧ edge J (bag (Q Z) r) (((Q Z).prod (C Z)).c y)

theorem recipeUnique (hj : Ternary Z J) (hf : Criterion Z h n b f)
    (t : Fin n → QuotM M × Tag κ) (y z : QuotM M × Tag κ)
    (a : Recipe Z h b J f t y) (d : Recipe Z h b J f t z) : y = z := by
  obtain ⟨s,r,i,hs,hi,e,inj,x,jx,fx⟩ := a
  obtain ⟨s',r',i',hs',hi',e',_,x',jx',fx'⟩ := d
  obtain ⟨rfl,rfl⟩ := alignment (Z:=Z) (h:=h) hs.1 hs'.1 (e.symm.trans e')
  obtain rfl := firstUnique hi hi'
  have same := hj.1.single inj jx jx'
  obtain ⟨k,rfl⟩ := Prod.mk.inj same
  exact Prod.ext k (hf.1.single (x:=(x,s)) hs fx fx')

end IU631
