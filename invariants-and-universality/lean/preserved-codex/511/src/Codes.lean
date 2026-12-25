import Rebase

/-!
Countable diagrams with their ordinary product measurable structure.
The coding uses no measurable structure on the monster.
-/

namespace IU.Ch5
variable {M I : Type} (T : Theory M I)

abbrev Code (U : Type) := ∀ n : ℕ, ↥(T.D (Fin n)) → (Fin n → U) → Prop

def diagram {U : Type} (f : U → M) : Code T U := fun _ p x => p.val (f ∘ x)

def Models (U : Type) := {q : Code T U // ∃ f : U → M,
  Function.Injective f ∧ Elementary T (Set.range f) ∧ diagram T f = q}

def Component (i : I) := {q : Code T ℕ // ∃ c : M, T.tag c = some i ∧
  ∃ f : ℕ → M, ClassModel T c f ∧ diagram T f = q}

instance (U : Type) : MeasurableSpace (Models T U) := by unfold Models; infer_instance
instance (i : I) : MeasurableSpace (Component T i) := by unfold Component; infer_instance

variable {T}
def CodeIso {U V : Type} (p : Code T U) (q : Code T V) :=
  ∃ e : U ≃ V, ∀ n P x, p n P x ↔ q n P (e ∘ x)

def Isomorphic {U V : Type} (p : Models T U) (q : Models T V) :=
  CodeIso (T := T) p.val q.val

def LocIso {i j : I} (p : Component T i) (q : Component T j) :=
  CodeIso (T := T) p.val q.val

theorem iso_diagram {U V : Type} (f : U → M) (g : V → M) :
    CodeIso (T := T) (diagram T f) (diagram T g) ↔ Iso T f g := by
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    intro α _ P hP x
    obtain ⟨n,⟨d⟩⟩ := Finite.exists_equiv_fin α
    have z := he n ⟨_, T.pull hP d⟩ (x ∘ d.symm)
    simpa [diagram, Function.comp_def] using z
  · rintro ⟨e,he⟩
    exact ⟨e, fun n p x => he (Fin n) p.val p.property x⟩

theorem realize_component (rich : Rich T) {i : I} {c : M} (hc : T.tag c = some i)
    (p : Component T i) : ∃ g, ClassModel T c g ∧ diagram T g = p.val := by
  obtain ⟨d,hd,f,hf,h⟩ := p.property
  obtain ⟨g,hg,ag⟩ := rebase rich hd hc hf
  refine ⟨g,hg,?_⟩
  rw [← h]
  exact funext fun n => funext fun Q => funext fun x => propext (ag _ _ Q.property x).symm

theorem measurable_local {Ω : Type} [MeasurableSpace Ω] {i : I}
    (p : Ω → Component T i) (h : Measurable p)
    (f : Ω → ℕ → M) (hf : ∀ ω, diagram T (f ω) = (p ω).val)
    {α : Type} [Finite α] {P : (α → M) → Prop} (hP : P ∈ T.D α) (x : α → ℕ) :
    MeasurableSet {ω | P (f ω ∘ x)} := by
  obtain ⟨n,⟨d⟩⟩ := Finite.exists_equiv_fin α
  let q : ↥(T.D (Fin n)) := ⟨_,T.pull hP d⟩
  have hh : Measurable fun ω => (p ω).val := measurable_subtype_coe.comp h
  have e : (fun ω => P (f ω ∘ x)) = (fun ω => (p ω).val n q (x ∘ d.symm)) := by
    funext ω
    rw [← hf]
    simp [diagram, q, Function.comp_def]
  rw [measurableSet_setOfPred, e]
  exact (measurable_pi_apply _).comp ((measurable_pi_apply q).comp ((measurable_pi_apply n).comp hh))

end IU.Ch5

#print axioms IU.Ch5.realize_component
#print axioms IU.Ch5.measurable_local
