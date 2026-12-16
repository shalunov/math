module

public import SeedNetwork
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Prod

@[expose] public section


/-! Partition the laboratories by the connected components of the
nonzero-minor graph. We index the parts by the original finite set;
unused labels give empty factors of complex dimension one. -/
open Finset
noncomputable section
namespace Marginal.Seed
variable {L : Type} [Fintype L] [DecidableEq L] {D : L → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

theorem component_labels (v : Product D → ℂ) :
    ∃ π : L → L, ∀ i j, π i=π j ↔ Relation.ReflTransGen (Edge v) i j := by
  have symm (i j : L) (e : Edge v i j) : Edge v j i := by
    exact ⟨Ne.symm e.1,fun h => e.2 (independent_swap (by simp [Ne.symm e.1]) h)⟩
  let R : Setoid L := {
    r := Relation.ReflTransGen (Edge v)
    iseqv := {
      refl := fun _ => .refl
      trans := fun p q => p.trans q
      symm := by
        intro i j h
        induction h with
        | refl => exact .refl
        | tail _ e ih => exact (Relation.ReflTransGen.single (symm _ _ e)).trans ih } }
  let q := Quotient.mk R
  refine ⟨fun i => (q i).out,?_⟩
  intro i j
  change (q i).out = (q j).out ↔ R.r i j
  constructor
  · intro h
    apply Quotient.exact
    exact (Quotient.out_eq (q i)).symm.trans ((congrArg q h).trans (Quotient.out_eq (q j)))
  · intro h
    exact congrArg Quotient.out (show q i = q j from Quotient.sound h)

abbrev Fiber (π : L → L) (c : L) := {p : L // π p = c}
abbrev Local (π : L → L) (D : L → Type) (c : L) := ∀ p : Fiber π c, D p.val

def group (π : L → L) (D : L → Type) : Product D ≃ Product (Local π D) :=
  Equiv.piCongrFiberwise (f:=π) (fun _ => Equiv.refl _)

lemma group_apply (π : L → L) (x : Product D) (c : L) (p : Fiber π c) :
    group π D x c p = x p.val := rfl

def zone (π : L → L) (U : Finset L) := univ.filter fun i => π i ∈ U

lemma regroup (π : L → L) (U : Finset L) (x y : Product D) :
    group π D (replace (zone π U) x y) = replace U (group π D x) (group π D y) := by
  funext c p
  rw [group_apply,replace,replace]
  by_cases hc : c ∈ U <;> simp [zone,p.property,hc,group_apply]

lemma components_factor {π : L → L} {v : Product D → ℂ}
    (h : ∀ i j, π i=π j ↔ Relation.ReflTransGen (Edge v) i j)
    (c : L) : Factors v (zone π {c}) := by
  apply factors_if_no_edge
  intro i hi j hj e
  have hij := (h i j).mpr (.single e)
  exact hj (by simpa [zone,← hij] using hi)

lemma patch_component {π : L → L} {v : Product D → ℂ}
    (h : ∀ i j, π i=π j ↔ Relation.ReflTransGen (Edge v) i j)
    (r x : Product D) (S : Finset L) {c : L} (hc : c ∉ S) :
    v r * v (replace (zone π (insert c S)) r x) =
      v (replace (zone π {c}) r x) * v (replace (zone π S) r x) := by
  obtain ⟨a,b,ha,hb,hv⟩ := components_factor h c
  let allx := replace (zone π (insert c S)) r x
  let onex := replace (zone π {c}) r x
  let prev := replace (zone π S) r x
  have e₁ : a allx = a onex := by
    apply ha;intro i hi
    have hi' : π i = c := by simpa [zone] using hi
    simp [allx,onex,replace,zone,hi']
  have e₂ : b allx = b prev := by
    apply hb;intro i hi
    have hi' : π i ≠ c := by simpa [zone] using hi
    simp [allx,prev,replace,zone,hi']
  have e₃ : a prev = a r := by
    apply ha;intro i hi
    have hi' : π i = c := by simpa [zone] using hi
    simp [prev,replace,zone,hi',hc]
  have e₄ : b onex = b r := by
    apply hb;intro i hi
    simp [onex,replace,hi]
  change v r * v allx = v onex * v prev
  rw [hv,hv allx,hv onex,hv prev,e₁,e₂,e₃,e₄];ring

#print axioms component_labels
#print axioms patch_component
end Marginal.Seed
end
