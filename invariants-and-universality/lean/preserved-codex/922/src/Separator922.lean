import Relation922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


namespace RealTests
open JPCube.Effective (Ar Fn RealVar)
open Computable
open IU923 (tape_fn tape_surj)
open Encodable (encode)
open TypicalConstantSelection (decodeD decodeD_encode pr_decodeD)

noncomputable section

def Simple (a : X → Prop) := A (fun x (_ : ℕ) => a x)
def Both (a : X → Prop) := Simple a ∧ Simple (fun x => ¬a x)
def Arithmetic (R : X → X → Prop) :=
  Ar (fun r (_ : ℕ) => R (data r) (data (slice r 0)))

variable {R : X → X → Prop} {a b : X → Prop}

theorem A.saturate {p : X → ℕ → Prop} (h : A p) (g : Arithmetic R) :
    A (fun x i => ∃ y, R x y ∧ p y i) := by
  obtain ⟨P,hp,e⟩ := h
  refine ⟨_,g.conj ((ar_slice hp).sub ((const 0).pair Computable.id)),fun x i => ?_⟩
  constructor
  · rintro ⟨y,c,d⟩
    obtain ⟨s,f,k⟩ := (e _ _).mp d
    obtain ⟨r,hr,hs⟩ := supplyAll x (fun _ => s)
    exact ⟨r,hr,by rw [hr,hs,f]; exact ⟨c,k⟩⟩
  rintro ⟨r,rfl,c,d⟩
  exact ⟨_,c,(e _ _).mpr ⟨_,rfl,d⟩⟩

theorem sequence (g : Arithmetic R) (ha : Simple a) (hb : Simple b) :
    ∃ u v : X → ℕ → Prop, A u ∧ A v ∧
      ∀ x i, let p := (i = 0 ∧ a x) ∨ (0 < i ∧ ∃ y, R x y ∧ u y (i-1))
             ¬(p ∧ b x) → (p → u x i) ∧ (b x → ¬u x i) ∧ (v x i ↔ ¬u x i) := by
  let f := fun x n => machine (left n) x (pair (left n) (right n - 1))
  have hf : A f := machine_A.sub (pl.to_comp.pair (Primrec₂.natPair.to_comp.comp
    pl.to_comp (Primrec.nat_sub.to_comp.comp pr.to_comp (const 1))))
  have d : A (fun _ n => right n = 0) := A.ar (.eq pr.to_comp (const 0))
  have c : A (fun _ n => 0 < right n) := A.ar (.lt (const 0) pr.to_comp)
  obtain ⟨w,v,hw,hv,h⟩ := split_compare ((d.and ha).or (c.and (hf.saturate g))) hb
  obtain ⟨e,he⟩ := machine_complete hw
  have k : Computable (fun i => pair e i) := Primrec₂.natPair.to_comp.comp (const e) Computable.id
  exact ⟨_,_,hw.sub k,hv.sub k,fun x i => by
    simpa only [left,right,unpair_pair,f,he] using h x (pair e i)⟩

theorem invariant_separator (g : Arithmetic R) (ha : Simple a) (hb : Simple b)
    (hd : ∀ x, a x → ¬b x) (hi : ∀ x y, R x y → b x → b y) :
    ∃ c, Both c ∧ (∀ x, a x → c x) ∧ (∀ x, b x → ¬c x) ∧
      ∀ x y, R x y → c y → c x := by
  obtain ⟨u,v,hu,hv,h⟩ := sequence g ha hb
  have s (n : ℕ) (x : X) : (b x → ¬u x n) ∧ (v x n ↔ ¬u x n) := by
    induction n generalizing x with
    | zero =>
      apply And.right (h x 0 ?_)
      rintro ⟨(⟨_,j⟩|⟨j,_⟩),k⟩
      · exact hd _ j k
      exact lt_irrefl _ j
    | succ n ih =>
      apply And.right (h x (n+1) ?_)
      rintro ⟨(⟨j,_⟩|⟨_,y,r,f⟩),k⟩
      · exact Nat.succ_ne_zero _ j
      exact (ih y).1 (hi x y r k) f
  have l : Simple (fun x => ∃ i, u x i) := A.ex (hu.sub snd)
  have m : Simple (fun x => ¬∃ i, u x i) :=
    (A.all (s := fun x (_ : ℕ) i => v x i) (hv.sub snd)).iff fun x _ =>
      (forall_congr' fun i => (s i x).2).trans not_exists.symm
  refine ⟨_,⟨l,m⟩,fun x e => ⟨0,(h x 0 (fun j => hd _ e j.2)).1 (.inl ⟨rfl,e⟩)⟩,
    fun x j ⟨i,e⟩ => (s i x).1 j e,?_⟩
  rintro x y r ⟨i,e⟩
  exact ⟨i+1,(h x (i+1) (fun j => (s i y).1 (hi _ _ r j.2) e)).1
    (.inr ⟨Nat.succ_pos _,y,r,e⟩)⟩

end
end RealTests
end IU922
