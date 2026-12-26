import IU922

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

open Compact (paths represents)
open TypicalConstantSelection (Tree Duo Rules Allowed Viable InTree RankIndex)

def RelTree (x : X) (B : S → Prop) :=
  ∃ i j : ℕ, (∀ s, machine i x (encode s) ↔ B s) ∧
    ∀ s, machine j x (encode s) ↔ ¬ B s

def Trim (B : S → Prop) :=
  (∀ t, B t → ∀ j, B (t.take j)) ∧ ∀ t, B t → ∃ j, B (t ++ [j])

def Bounded (B : S → Prop) :=
  ∀ k, ∃ m, ∀ t, (t : S).length = k+1 → B t → t.getD k 0 ≤ m

def compactAt (U : Set X) (y : X) (B : S → Prop) :=
  Trim B ∧ Bounded B ∧ paths B ⊆ U ∧ y ∈ paths B

def roof (x : X) (U : Set X) (y : X) := ∃ B, RelTree x B ∧ compactAt U y B

theorem rel_of_tests {p q : X → S → Prop} (hp : A p) (hq : A q)
    {x : X} {B : S → Prop} (h : ∀ i, p x i ↔ B i) (g : ∀ i, q x i ↔ ¬B i) :
    RelTree x B := by
  obtain ⟨i,hi⟩ := machine_complete (hp.sub pr_decodeD.to_comp)
  obtain ⟨j,hj⟩ := machine_complete (hq.sub pr_decodeD.to_comp)
  exact ⟨i,j,fun s => by simp only [hi,decodeD_encode,h],
    fun s => by simp only [hj,decodeD_encode,g]⟩

structure Catalogue where
  yes : X → ℕ × S → Prop
  no : X → ℕ × S → Prop
  ok : X → ℕ → Prop
  pos : A yes
  neg : A no
  bad : A (fun x n => ¬ok x n)
  dual : ∀ x n, ok x n → ∀ s, no x (n,s) ↔ ¬yes x (n,s)
  full : ∀ x B, RelTree x B → ∃ n, ok x n ∧ (fun s => yes x (n,s)) = B

theorem catalogue : Nonempty Catalogue := by
  let p := fun x n => machine (left (left n)) x (right n)
  let q := fun x n => machine (right (left n)) x (right n)
  have hp : A p := machine_A.sub ((pl.to_comp.comp pl.to_comp).pair pr.to_comp)
  have hq : A q := machine_A.sub ((pr.to_comp.comp pl.to_comp).pair pr.to_comp)
  obtain ⟨u,v,a,b,g⟩ := split_compare hp hq
  let k := fun z : ℕ × S => pair z.1 (encode z.2)
  have c : Computable k := Primrec₂.natPair.to_comp.comp fst (Computable.encode.comp snd)
  let ok := fun x n => ∀ s, ¬(p x (k (n,s)) ∧ q x (k (n,s)))
  refine ⟨⟨_,_,ok,a.sub c,b.sub c,?_,fun x n h s => (g x _ (h s)).2.2,?_⟩⟩
  · exact (A.ex (s := fun x n s => p x (k (n,s)) ∧ q x (k (n,s)))
      ((hp.and hq).sub c)).iff fun _ _ => by simp [ok]
  rintro x B ⟨i,j,hi,hj⟩
  have d : ok x (pair i j) := by simp [ok,p,q,k,left,right,hi,hj]
  refine ⟨pair i j,d,?_⟩
  funext s
  obtain ⟨e,f,_⟩ := g x _ (d s)
  simp only [p,q,k,left,right,unpair_pair,hi,hj] at e f
  exact propext ⟨fun z => of_not_not (fun w => f w z),e⟩

def Catalogue.tree (c : Catalogue) (x : X) (n : ℕ) := fun s => c.yes x (n,s)

theorem Catalogue.rel (c : Catalogue) (x : X) (n : ℕ) (h : c.ok x n) :
    RelTree x (c.tree x n) :=
  rel_of_tests (c.pos.sub ((const n).pair Computable.id)) (c.neg.sub ((const n).pair Computable.id))
    (fun _ => Iff.rfl) (c.dual _ _ h)

theorem bounded_compact {B : S → Prop} (h : Bounded B) : IsCompact (paths B) := by
  choose d hd using h
  apply (isCompact_pi_infinite (fun i => (Set.finite_Iic (d i)).isCompact)).of_isClosed_subset
  · have e : paths B = (fun x : X => (x,x)) ⁻¹' TypicalConstantSelection.body (fun p => B p.1) := rfl
    rw [e]
    exact (TypicalConstantSelection.body_closed _).preimage (continuous_id.prodMk continuous_id)
  intro x hx k
  have g := hd k (pref x (k+1)) (len _ _) (hx _)
  rwa [get x (Nat.lt_succ_self k)] at g

end
end RealTests
end IU922
