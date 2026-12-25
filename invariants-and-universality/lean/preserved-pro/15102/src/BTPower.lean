import BHost
import BTGenerated

/-! The generated subalgebra in the product of all masked evaluations.
Deleting a block acts by precomposition with removal from the mask. -/
namespace Blocks
universe u
open scoped Classical
open Table
variable {k I J B : Type u} [Field k] {lie : Bool} {T : Set (Term k × Term k)}

def jointMul (H : I → Algebra k) :
    ((i : I) → (H i).V) →ₗ[k] ((i : I) → (H i).V) →ₗ[k] ((i : I) → (H i).V) :=
  LinearMap.mk₂ k (fun x y i => (H i).op (x i) (y i))
    (fun x y z => funext fun i => by simp)
    (fun r x y => funext fun i => by simp)
    (fun x y z => funext fun i => by simp)
    (fun r x y => funext fun i => by simp)

theorem joint_models (H : I → Algebra k) (h : ∀ i, Models lie T (H i).op) :
    Models lie T (jointMul H) := by
  refine ⟨?_,?_⟩
  · have law (i : I) := (h i).1
    unfold Width.Law at *
    split
    · next hl =>
        have hlaw (i : I) := (ite_eq_left hl).mp (law i)
        exact ⟨fun x => funext fun i => (hlaw i).1 (x i),
          fun x y z => funext fun i => (hlaw i).2 (x i) (y i) (z i)⟩
    · next hl =>
        have hlaw (i : I) := (ite_eq_right hl).mp (law i)
        exact fun x y z => funext fun i => hlaw i (x i) (y i) (z i)
  · intro e he v
    funext i
    let p : ((j : I) → (H j).V) →ₗ[k] (H i).V := LinearMap.proj i
    have hp (x y) : p (jointMul H x y) = (H i).op (p x) (p y) := rfl
    change p (eval _ _ _) = p (eval _ _ _)
    rw [map_eval p hp, map_eval p hp, (h i).2 e he]

theorem product_generated (H : I → Algebra k) (h : ∀ i, Models lie T (H i).op)
    (g : ∀ i, J → (H i).V) (b : J → B) :
    ∃ E : Algebra k, ∃ e : J → E.V, Models lie T E.op ∧ Width.AlgGenerates E.op e ∧
      Width.BlockDeletes E.op e b ∧
      ∃ p : ∀ i, Set B → E.V →ₗ[k] (H i).V,
        (∀ i s x y, p i s (E.op x y) = (H i).op (p i s x) (p i s y)) ∧
        (∀ i s j, p i s (e j) = if b j ∈ s then g i j else 0) ∧
        (∀ x y, (∀ i s, p i s x = p i s y) → x = y) := by
  let A := (i : I) → (H i).V
  let P := piMul (jointMul H) (Set B)
  let a : J → Set B → A := fun j s i => if b j ∈ s then g i j else 0
  let G := hull P a
  let q := Table.prod P a
  let e := label P a
  let read (s : Set B) : G →ₗ[k] A := (LinearMap.proj s).domRestrict G
  have hom (s : Set B) (x y : G) :
      read s (q x y) = jointMul H (read s x) (read s y) := rfl
  have sep (x y : G) (hy : ∀ s, read s x = read s y) : x = y := Subtype.ext (funext hy)
  have modl : Models lie T q := models_of_separating (joint_models H h) read hom sep
  let p (i : I) (s : Set B) : G →ₗ[k] (H i).V := (LinearMap.proj i).comp (read s)
  refine ⟨⟨G,inferInstance,inferInstance,q⟩,e,modl,generates P a,?_,p,fun _ _ _ _ => rfl,
    fun _ _ _ => rfl,fun x y he => sep x y fun s => funext fun i => he i s⟩
  intro l
  let d : (Set B → A) →ₗ[k] (Set B → A) := LinearMap.pi fun s => LinearMap.proj (s \ {l})
  have kill (j : J) (hj : b j = l) : d (a j) = 0 := by
    funext s i
    change a j (s \ {l}) i = 0
    simp [a,hj]
  have keep (j : J) (hj : b j ≠ l) : d (a j) = a j := by
    funext s i
    change a j (s \ {l}) i = a j s i
    simp [a,hj]
  have hg (j : J) : d (a j) ∈ G := by
    by_cases hj : b j = l
    · rw [kill _ hj]
      exact G.zero_mem
    · rw [keep _ hj]
      exact Built.gen j
  obtain ⟨f,hf,act⟩ := restricts P a d (fun _ _ => rfl) hg
  exact ⟨f,hf,fun j hj => Subtype.ext ((act j).trans (kill j hj)),
    fun j hj => Subtype.ext ((act j).trans (keep j hj))⟩

end Blocks
