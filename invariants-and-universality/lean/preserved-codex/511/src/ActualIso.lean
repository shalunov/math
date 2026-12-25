import Genuine
import Presentation

/-! Isomorphism of the output diagrams of `ind:thm:class` is isomorphism
in the original first-order language (Independent-Classes.tex, lines 97–100). -/

open FirstOrder

namespace IU.Ch5

private theorem enumeration {M U : Type} {L : Language.{0,0}} [L.Structure M]
    (N : L.ElementarySubstructure M) (f : U → M)
    (hf : Function.Injective f) (hn : (N : Set M) = Set.range f) :
    ∃ e : U ≃ N, ∀ u, N.subtype (e u) = f u := by
  let a (u : U) : N := ⟨f u, show f u ∈ (N : Set M) by rw [hn]; exact Set.mem_range_self u⟩
  have bij : Function.Bijective a := by
    constructor
    · exact fun _ _ h => hf (congrArg Subtype.val h)
    · intro x
      have hx : x.val ∈ Set.range f := hn ▸ x.property
      obtain ⟨u,hu⟩ := hx
      exact ⟨u,Subtype.ext hu⟩
  exact ⟨Equiv.ofBijective a bij, fun _ => rfl⟩

/-- Naming every parameter-free formula leaves isomorphism unchanged
on the elementary substructures, even with different enumerations. -/
theorem actual_iso {M I U V : Type} (L : FirstOrder.Language.{0,0}) [L.Structure M]
    (T : Theory M I) (hD : ∀ (α : Type) [Finite α] (P : (α → M) → Prop),
      P ∈ T.D α ↔ (∅ : Set M).Definable L P)
    (f : U → M) (g : V → M) (hf : Function.Injective f) (hg : Function.Injective g)
    (N P : L.ElementarySubstructure M) (hn : (N : Set M) = Set.range f)
    (hp : (P : Set M) = Set.range g) :
    CodeIso (T := T) (diagram T f) (diagram T g) ↔ Nonempty (N ≃[L] P) := by
  obtain ⟨a,ha⟩ := enumeration N f hf hn
  obtain ⟨b,hb⟩ := enumeration P g hg hp
  rw [iso_diagram]
  constructor
  · rintro ⟨e,he⟩
    let d : N ≃ P := (a.symm.trans e).trans b
    have elem : ∀ ⦃n⦄ (φ : L.Formula (Fin n)) (x : Fin n → N),
        φ.Realize (d ∘ x) ↔ φ.Realize x := by
      intro n φ x
      have defn := (hD (Fin n) (fun w => φ.Realize w)).mpr
        (Set.empty_definable_iff.mpr ⟨φ,rfl⟩)
      have left : P.subtype ∘ d ∘ x = g ∘ e ∘ a.symm ∘ x := funext fun _ => hb _
      have right : N.subtype ∘ x = f ∘ a.symm ∘ x := by
        funext i
        exact (congrArg N.subtype (a.apply_symm_apply (x i))).symm.trans (ha _)
      rw [← P.subtype.map_formula, ← N.subtype.map_formula, left, right]
      exact (he (Fin n) _ defn (a.symm ∘ x)).symm
    let m : N ↪ₑ[L] P := ⟨d,elem⟩
    exact ⟨⟨d,fun {_} F x => m.map_fun F x,fun {_} R x => m.map_rel R x⟩⟩
  · rintro ⟨d⟩
    let e := (a.trans d.toEquiv).trans b.symm
    refine ⟨e,?_⟩
    intro α _ Q hQ x
    obtain ⟨φ,hφ⟩ := Set.empty_definable_iff.mp ((hD α Q).mp hQ)
    have left : N.subtype ∘ a ∘ x = f ∘ x := funext fun _ => ha _
    have right : P.subtype ∘ d.toElementaryEmbedding ∘ a ∘ x = g ∘ e ∘ x := by
      funext i
      exact (congrArg P.subtype (b.apply_symm_apply (d (a (x i))))).symm.trans (hb _)
    have eq : Q = fun w => φ.Realize w := hφ
    simp only [eq, ← left, ← right, N.subtype.map_formula, P.subtype.map_formula,
      d.toElementaryEmbedding.map_formula]

end IU.Ch5

#print axioms IU.Ch5.actual_iso
