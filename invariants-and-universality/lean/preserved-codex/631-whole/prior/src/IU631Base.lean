import IU823Sets
import IU634SimultaneousThinning
import Mathlib.Data.Finset.Sort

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

theorem fixed (A : Box Z α) (P : Prop) : D A (fun _ => P) := by
  have h := (V.self A).eq (V.self A)
  by_cases e : P
  · exact h.congr fun _ => iff_of_true rfl e
  · exact h.not.congr fun _ => iff_of_false (fun h => h rfl) e

theorem anyF {ι : Type} [Finite ι] {p : α → ι → Prop}
    (h : ∀ i, D A (fun x => p x i)) : D A (fun x => ∃ i, p x i) := by
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, D A (fun x => ∃ i ∈ s, p x i) from
    (this Finset.univ).congr fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (fixed A False).congr fun _ => by simp
  | @insert i s _ ih => exact ((h i).or ih).congr fun _ => by simp

theorem everyF {ι : Type} [Finite ι] {p : α → ι → Prop}
    (h : ∀ i, D A (fun x => p x i)) : D A (fun x => ∀ i, p x i) :=
  (anyF (p:=fun x i => ¬ p x i) (fun i => (h i).not)).not.congr fun _ => by simp

def cut (A : Box Z α) {P : α → Prop} (h : D A P) : Box Z {x // P x} :=
  Box.make Z (fun x => A.c x.val) h.restrict

theorem down {P : α → Prop} (h : D A P) :
    V (cut A h) (fun x => A.c x.val) := V.self _

theorem finiteRange {ι : Type} [Finite ι] (B : Box Z β) {g : α → ι → β}
    (h : ∀ i, V A (fun a => B.c (g a i))) :
    V A (fun a => ZFSet.range (fun i => B.c (g a i))) := by
  apply V.subset B
  · intro a z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact (B.spec _).mpr ⟨_,rfl⟩
  · refine (anyF (p:=fun a i => B.c (g a.1 i) = B.c a.2)
      fun i => ((h i).up B).eq (V.snd A B)).congr fun _ => ZFSet.mem_range.symm

def graph (B : Box Z β) (f : Fin n → β) : U :=
  ZFSet.range (fun i => pair (IU1082.nat i.val) (B.c (f i)))

theorem atGraph {f : Fin n → β} {i : Fin n} {t : U} :
    pair (IU1082.nat i.val) t ∈ graph B f ↔ B.c (f i) = t := by
  rw [graph,ZFSet.mem_range]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨e,k⟩ := ZFSet.pair_injective h
    cases Fin.ext (IU1082.nat_injective e)
    exact k
  · exact fun h => ⟨i,by rw [h]⟩

theorem pack (B : Box Z β) {f : α → Fin n → β}
    (h : ∀ i, V A (fun x => B.c (f x i))) : V A (fun x => graph B (f x)) :=
  finiteRange ((N Z).prod B) (g:=fun x i => (i.val,f x i))
    (fun i => (V.const (Z.natural i.val)).pairing (h i))

theorem project {f : α → Fin n → β} (h : V A (fun x => graph B (f x))) (i : Fin n) :
    V A (fun x => B.c (f x i)) := by
  apply V.of_def (r:=fun x => f x i) B
  exact (((V.const (Z.natural i.val)).pairing (V.snd A B)).mem
    (h.up B)).congr fun _ => atGraph.trans eq_comm

def vec (B : Box Z β) (n : ℕ) : Box Z (Fin n → β) :=
  Box.make Z (graph B) (by
    induction n with
    | zero =>
      let f : Fin 0 → β := Fin.elim0
      have e (g : Fin 0 → β) : graph B g = ∅ := by
        ext z
        simp [graph]
      refine ⟨_,Z.basic.singleton Z.empty,fun t => ?_⟩
      rw [ZFSet.mem_singleton]
      exact ⟨fun k => ⟨f,(e f).trans k.symm⟩,by rintro ⟨g,rfl⟩; exact e g⟩
    | succ n ih =>
      let T := Box.make Z (graph (n:=n) B) ih
      let F (x : β × (Fin n → β)) : Fin (n+1) → β := Fin.cons x.1 x.2
      have p : V (B.prod T) (fun x => graph B (F x)) := by
        apply pack
        intro i
        cases i using Fin.cases with
        | zero => exact V.fst B T
        | succ j => exact project (f:=Prod.snd) (B:=B) (V.snd B T) j
      obtain ⟨s,hs,es⟩ := p
      have v : V (B.prod T) (fun x => graph B (F x)) := ⟨s,hs,es⟩
      let W := ((N Z).prod B).sub
      have sub (f : Fin (n+1) → β) : graph B f ⊆ ((N Z).prod B).set := by
        intro t ht
        obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ht
        exact (((N Z).prod B).spec _).mpr ⟨(i.val,f i),rfl⟩
      have pred := D.ex (A:=W) (r:=fun x y => W.c x = graph B (F y)) (B.prod T)
        ((V.fst W _).eq (v.comp (r:=Prod.snd) (V.snd W _)))
      obtain ⟨b,hb,eb⟩ := pred.set
      refine ⟨b,hb,fun t => (eb _).trans ?_⟩
      constructor
      · rintro ⟨x,⟨y,e⟩,rfl⟩
        exact ⟨F y,e.symm⟩
      · rintro ⟨f,rfl⟩
        let y := (f 0,fun i : Fin n => f i.succ)
        have e : F y = f := by funext i; cases i using Fin.cases <;> rfl
        have hm : graph B f ∈ M := e ▸ v.memM y
        exact ⟨⟨_,hm,sub f⟩,⟨y,by rw [e]; rfl⟩,rfl⟩)

theorem entry (B : Box Z β) (i : Fin n) :
    V (vec B n) (fun x => B.c (x i)) :=
  project (f:=id) (B:=B) (V.self (vec B n)) i

theorem injD (B : Box Z β) (inj : Function.Injective B.c) (n : ℕ) :
    D (vec B n) Function.Injective := by
  apply (everyF (p:=fun f i => ∀ j, f i = f j → i = j) (A:=vec B n) ?_).congr
  · exact fun _ => ⟨fun h _ _ => h _ _,fun h _ _ e => h e⟩
  · intro i
    apply everyF
    intro j
    exact (((entry B i).eq (entry B j)).congr (fun _ => inj.eq_iff)).imp (fixed _ _)

end IU631
