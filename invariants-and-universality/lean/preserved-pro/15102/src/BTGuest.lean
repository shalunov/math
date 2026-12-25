import BHBasic
import BTGenerated

/-!
An algebra in the original variety representing any Boolean array.
Use a subalgebra of a power indexed by assignments satisfying the
required zero equations. A surviving word is read by a single
assignment concentrated on its tagged inputs.
-/
namespace Blocks
universe u
open scoped Classical
variable {k A X : Type u} [Field k] [AddCommGroup A] [Module k A]
  {m : A →ₗ[k] A →ₗ[k] A} {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}

namespace Table

def Assign (m : A →ₗ[k] A →ₗ[k] A) (D : (Fin (n+1) → X) → Bool) :=
  {s : Fin (n+1) × X → A //
    ∀ x, D x = false → word m n (fun i => s (i,x i)) = 0}

variable (m) (D : (Fin (n+1) → X) → Bool)

def coord (j : Fin (n+1) × X) (s : Assign m D) : A := s.val j

noncomputable def drop (j : Fin (n+1) × X) (s : Assign m D) : Assign m D :=
  ⟨fun l => if l = j then 0 else s.val l, by
    intro x hx
    by_cases h : ∃ i, (i,x i) = j
    · obtain ⟨i,hi⟩ := h
      apply word_zero _ _ _ i
      exact ite_eq_left hi
    · have h' (i : Fin (n+1)) : (i,x i) ≠ j := fun he => h ⟨i,he⟩
      simp only [ite_eq_right (h' _)]
      exact s.property x hx⟩

theorem drop_acts (j : Fin (n+1) × X) :
    ∃ p : Assign m D → Assign m D, (∀ s, coord m D j (p s) = 0) ∧
      ∀ l, l ≠ j → ∀ s, coord m D l (p s) = coord m D l s :=
  ⟨drop m D j, fun _ => ite_eq_left rfl, fun _ h _ => ite_eq_right h⟩

noncomputable def focused (x : Fin (n+1) → X) (hx : D x = true) (v : Fin (n+1) → A) :
    Assign m D :=
  ⟨fun j => if j.2 = x j.1 then v j.1 else 0, by
    intro y hy
    have ne : y ≠ x := by intro e; rw [e,hx] at hy; contradiction
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    apply word_zero _ _ _ i
    exact ite_eq_right hi⟩

theorem focused_read (x : Fin (n+1) → X) (hx : D x = true) (v : Fin (n+1) → A) :
    (fun i => coord m D (i,x i) (focused m D x hx v)) = v :=
  funext fun _ => ite_eq_left rfl

end Table

open Table

theorem table_guest (hm : Models lie T m) (v : Fin (n+1) → A) (hv : word m n v ≠ 0)
    (D : (Fin (n+1) → X) → Bool) :
    ∃ (G : Type u) (_add : AddCommGroup G) (_mod : Module k G)
      (q : G →ₗ[k] G →ₗ[k] G) (g : Fin (n+1) × X → G),
      Models lie T q ∧ Width.AlgGenerates q g ∧ Width.BlockDeletes q g id ∧
      ∀ x, word q n (fun i => g (i,x i)) ≠ 0 ↔ D x = true := by
  let S := Assign m D
  let P := piMul m S
  let a := coord m D
  let G := hull P a
  let q := Table.prod P a
  let g := label P a
  let read (s : S) : G →ₗ[k] A := (LinearMap.proj s).domRestrict G
  have hom (s : S) (x y : G) : read s (q x y) = m (read s x) (read s y) := rfl
  have sep (x y : G) (h : ∀ s, read s x = read s y) : x = y := Subtype.ext (funext h)
  have modl : Models lie T q := models_of_separating hm read hom sep
  refine ⟨G,inferInstance,inferInstance,q,g,modl,generates P a,
    pullback_deletes m a (drop_acts m D),fun x => ?_⟩
  have readout (s : S) : read s (word q n (fun i => g (i,x i))) =
      word m n (fun i => coord m D (i,x i) s) :=
    map_word (read s) (hom s) n _
  constructor
  · intro h
    by_contra hx
    apply h
    apply sep
    intro s
    rw [readout, map_zero]
    exact s.property x (Bool.eq_false_iff.mpr hx)
  · intro hx h
    have h' := readout (focused m D x hx v)
    rw [focused_read, h, map_zero] at h'
    exact hv h'.symm

end Blocks
