import RR.ModelTable
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

/-- A family with one internal definition, including the index variable. -/
def FamilyD (M : Model.{u}) (D : N M → Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M},
    Num A i → RV A x → RV A (fun z => D (i z) (x z))

def append (g : Real M → Real M) (a : Real M) := join a (g a)

variable {g : Real M → Real M} {T : N M → Real M → Real M}

theorem appendD {a : Γ → Real M} (g' : Field (fun t => (g t).v)) (v : RV A a) :
    RV A (fun z => append g (a z)) := v.join (show RV A (fun z => g (a z)) from g'.graph v)

/-- The chosen numerical program depends only on the index and the visible
prefix. Its specification imposes no correctness requirement when the two
appended outputs fail to have the same degree. -/
theorem edge_table (ad : AD M) (g' : Field (fun t => (g t).v)) (d : FamilyD M T)
    (k n : N M) : ∃ (U : Real M) (m L : N M), Thin (OpenAt U 0) k ∧
    ∀ a, ¬OpenAt U 0 a → ∀ i, i < n →
      degree (append g a) = degree (append g (T i a)) →
        Finite.Implements (append g a) (program m L i a) (bit (append g (T i a))) := by
  let P := fun i e a => degree (append g a) = degree (append g (T i a)) →
    Finite.Implements (append g a) e (bit (append g (T i a)))
  have u : Requests M P := by
    intro Γ A i j x s e v
    have l := appendD g' v
    have r := appendD g' (d s v)
    exact ((V.degree l).eq (V.degree r)).imp (Program.implementsD l e r)
  apply finite_table ad u
  intro i _ a
  by_cases b : degree (append g a) = degree (append g (T i a))
  · obtain ⟨e,t⟩ := Finite.compile ((degree_eq _ _).mp b).2
    exact ⟨e,fun _ => t⟩
  exact ⟨0,fun q => (b q).elim⟩

end RR.Internal
