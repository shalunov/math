import IUGregoryCanonicalFragmentLanguageCore
import IUGregoryActualCanonicalSharedTypedRawShape
import IUGregoryActualCanonicalOmegaStandard

open Set Function
open scoped Classical
universe u v

namespace InvariantsUniversality.GregoryFragment

theorem ModelsIndexGraph.values_unique {D : Type u} {I : Type v} {R : D → D → Prop}
    {idx val val' : I → D} {g : D} (hi : Injective idx)
    (h₁ : ModelsIndexGraph R idx val g) (h₂ : ModelsIndexGraph R idx val' g) :
    val = val' := by
  funext i
  obtain ⟨p,hp,h₁i⟩ := h₁.1 i
  obtain ⟨j,h₂j⟩ := h₂.2 p hp
  obtain ⟨hi',he⟩ := h₁i.components_unique h₂j
  exact (hi hi').symm ▸ he

theorem RawAtomFrame.fields_unique {D : Type u} {R : D→D→Prop}
    {x tag sym dom args tag' sym' dom' args' : D}
    (h : RawAtomFrame R x tag sym dom args) (h' : RawAtomFrame R x tag' sym' dom' args') :
    tag=tag' ∧ sym=sym' ∧ dom=dom' ∧ args=args' := by
  obtain ⟨p,q,hp,hq,hQ⟩ := h
  obtain ⟨p',q',hp',hq',hQ'⟩ := h'
  obtain ⟨e,rfl⟩ := hp.components_unique hp'
  obtain ⟨f,rfl⟩ := hq.components_unique hq'
  exact ⟨e,f,hQ.components_unique hQ'⟩

theorem TypedRawAtomTape.has_tag {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {k n x tag sym : ℕ}
    {e : Fin k→Fin n} (h : TypedRawAtomTape (E:=E) nums x tag sym e) :
    ∃ p, ModelsSetPair (rawMem E) x tag p := by
  obtain ⟨g,⟨p,q,hP,_,_⟩,_⟩ := h
  exact ⟨p,hP⟩

theorem TypedRawAtomTape.same_interpretation {A : Type u} {E : ℕ→ℕ→Bool}
    {nums : ℕ→ℕ} {ω k k' n x atom sym sym' : ℕ} {e : Fin k→Fin n} {e' : Fin k'→Fin n}
    (H : OmegaStandard E nums ω) (I : RelationTape A) (t : Fin n→A)
    (h : TypedRawAtomTape (E:=E) nums x atom sym e)
    (h' : TypedRawAtomTape (E:=E) nums x atom sym' e') :
    I k sym (t ∘ e) ↔ I k' sym' (t ∘ e') := by
  obtain ⟨g,hP,hG⟩ := h
  obtain ⟨g',hP',hG'⟩ := h'
  obtain ⟨_,rfl,ek,rfl⟩ := hP.fields_unique hP'
  have r : k=k' := H.nat_injective ek
  subst k'
  have ee : e=e' := by
    funext i
    apply Fin.ext
    apply H.nat_injective
    exact congrFun (hG.values_unique (fun a b h => Fin.ext (H.nat_injective h)) hG') i
  rw [ee]

end InvariantsUniversality.GregoryFragment
