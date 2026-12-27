import TestGraph1795

/-! One graph of streams on the tagged face set yields one graph of
labels there. All embeddings must use the same labels on shared faces. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 
variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
  {J F W table : S.{u}} {L : List S.{u}}

namespace Coding
variable (C : Coding V O K Rl)

theorem labelUnique (c : Frame V m) {a t l r : S.{u}} (hl : l ∈ K) (hr : r ∈ K)
    (u : C.label a t l) (v : C.label a t r) : l.Equiv r := by
  obtain ⟨b,hb,e,f⟩ := u
  obtain ⟨d,hd,g,k⟩ := v
  apply C.bitEq c hl hr
  intro i hi
  rw [C.readBit hl hb e,C.readBit hr hd g,f _ hi,k _ hi]

def labelsAt (F a i l : S.{u}) :=
  ∃ t ∈ C.streams, pairSet i t ∈ F ∧ C.label a t l

theorem applyLabels (c : Frame V m) {a Z : S.{u}} (hz : Z ∈ V) (ha : a ∈ K)
    (hf : F ∈ V) (u : SetFunction Z C.streams F) :
    ∃ g ∈ V, Graph Z K g (C.labelsAt F a) := by
  have d : Relation c (C.labelsAt F a) := fun x y => (con c C.streamsIn).some
    (((con c hf).edge x.wk (var c)).and (C.labelD (con c (c.down C.kappa ha)) (var c) y.wk))
  apply d.graph hz C.kappa
  intro i hi
  obtain ⟨t,ht,it⟩ := (u.2 _ hi).1
  obtain ⟨l,hl,ll⟩ := C.hasLabel c ha ht
  refine ⟨⟨l,hl,t,ht,it,ll⟩,?_⟩
  rintro y hy z hz' ⟨t₁,h₁,g₁,l₁⟩ ⟨t₂,h₂,g₂,l₂⟩
  have eq := (u.2 _ hi).2 _ h₁ _ h₂ g₁ g₂
  have r : Relation c (C.label a) := fun x y => C.labelD (con c (c.down C.kappa ha)) x y
  exact C.labelUnique c hy hz' ((r.congr (c.down C.streamsIn h₁)
    (c.down C.kappa hy) eq (.refl _)).mp l₁) l₂

end Coding

namespace Hosts
variable {H : Hosts V} {C : Coding V (segment M ℵ₀) (segment M κ) Rl}

theorem Miss.streamDisagreement [Fintype I] (b : H.Miss C L v J W table) (d : DomainsIn V θ v)
    (c : Frame V m) {host a : S.{u}} (hh : host ∈ J) (ha : a ∈ segment M κ)
    (hf : F ∈ V) (f : SetFunction (axisSet M (TaggedFace X)) C.streams F) :
    ∃ g ∈ v.assignments, Graph (axisSet M (TaggedFace X)) (segment M κ) g (C.labelsAt F a) ∧
      ∃ x : Tuple (Axes X M), ∃ t ∈ v.args, ∃ y ∈ v.reals,
        pairSet (key M (coord X (forget X x))) y ∈ table ∧
        (∀ i : I, ∃ l ∈ segment M κ, pairSet (key M i) l ∈ t ∧
          ∃ s ∈ C.streams, pairSet (slot X M x i) s ∈ F ∧ C.label a s l) ∧
        ∃ k ∈ segment M ℵ₀, ¬(k ∈ y ↔ H.read C L host t k) := by
  obtain ⟨g,hg,h⟩ := C.applyLabels c d.faces ha hf f
  obtain ⟨x,t,ht,y,hy,e,q,fail⟩ := b.disagree d c hh hg h.1
  refine ⟨g,(d.exact.labelSet _ hg).mpr h.1,h,x,t,ht,y,hy,e,fun i => ?_,fail⟩
  obtain ⟨l,hl,p,r⟩ := q i
  exact ⟨l,hl,r,(h.2 _ (d.faceMem x i) _ hl).mp p⟩

end Hosts

end IU1795.Ordinary
end
