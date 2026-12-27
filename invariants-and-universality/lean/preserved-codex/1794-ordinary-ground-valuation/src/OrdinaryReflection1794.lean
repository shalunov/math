import OrdinaryMinimum1794

/-! Truth at the precise predicates of the original face-domain calculation,
including mixed lengths. No truth lemma for a separate forcing language. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable [Nontrivial I] {X : I → Type u}

def Hit (e : Presentation P B) (H : FilterOn M P) (b : B) :=
  ∃ p ∈ H.carrier, e.image p ≤ b

structure Reflection (e : Presentation P B) (H : FilterOn M P) (X : I → Type u)
    (κ : Cardinal.{u}) : Prop where
  oldAxes : ∀ i, axisSet M (X i) ∈ base M
  oldSites : axisSet M (sites X) ∈ base M
  oldFaces : axisSet M (TaggedFace X) ∈ base M
  graph : ∀ t : I → Name B, Own M t → ∀ z, z ∈ eval e H (graph t) ↔
    ∃ i : I, Has M i ∧ z.Equiv (pairSet (key M i) (eval e H (t i)))
  allInputs : ∀ z, z ∈ (view e H X κ).args ↔ ∃ t : I → Trace M (Color κ),
    z.Equiv (eval e H (IU1631.graph (input B t)))
  run : ∀ D : Name B, Own M D → ∀ A : Name B, Own M A → ∀ F : Name B, Own M F →
    (Hit e H (Full.run X κ D A F) ↔
      (view e H X κ).Runs (eval e H D) (eval e H A) (eval e H F))
  row : ∀ J : Name B, Own M J → ∀ W : Name B, Own M W → ∀ A : Name B, Own M A →
    (Hit e H (Full.row X κ J W A) ↔
      (view e H X κ).Row (eval e H J) (eval e H W) (eval e H A))
  arrays : ∀ J : Name B, Own M J → (Hit e H (Full.arrays X κ J) ↔
    (view e H X κ).Arrays (extension H) (eval e H J))
  families : ∀ J : Name B, Own M J → (Hit e H (Full.families X κ J) ↔
    (view e H X κ).Families (extension H) (eval e H J))
  lists : ∀ J : Name B, Own M J → FullFunctions (extension H) (eval e H J)
    (view e H X κ).rules (eval e H (space J (decoders B I κ)))

theorem reflection [Fintype I] (X : I → Type u) (κ θ : Cardinal.{u}) (e : Presentation P B) :
    ∀ᶠ M in club, ∀ H : FilterOn M P, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e H m → Domains G κ X → Reflection e H X κ := by
  have hr := diagonal fun D : Name B => diagonal fun A => diagonal fun F => Full.runT X κ D A F
  have hw := diagonal fun J : Name B => diagonal fun W => diagonal fun A => Full.rowT κ X J W A
  have ha := diagonal fun J : Name B => Full.arraysT X κ J
  have hf := diagonal fun J : Name B => Full.familiesT X κ J
  filter_upwards [hr,hw,ha,hf,each (fun M i => Own M (carrierCode (X i))) (fun i => own _),
    own (carrierCode (sites X)),own (carrierCode (TaggedFace X))] with M r w a f h s z H G m l d
  refine ⟨fun i => (base_mem _).mpr ⟨_,h i,.refl _⟩,(base_mem _).mpr ⟨_,s,.refl _⟩,
    (base_mem _).mpr ⟨_,z,.refl _⟩,fun t => l.graph_mem d.frame.index,
    ?_,?_,?_,?_,?_,fun J hj => l.funSpace hj d.frame.decoderOwn⟩
  · intro y
    change y ∈ eval e H (inputs B I κ) ↔ _
    rw [PSet.Mem.congr_right (l.toChart.evaluated d.frame.inputOwn),collapse_mem]
    have he (t : I → Trace M (Color κ)) :=
      l.toChart.evaluated (d.frame.index.code _ (d.frame.sound.inputs t)).1
    constructor
    · rintro ⟨x,hx,ex⟩
      obtain ⟨t,rfl⟩ := (d.all_inputs x).mp hx
      exact ⟨_,ex.trans (he t).symm⟩
    · rintro ⟨t,et⟩
      exact ⟨_,(d.all_inputs _).mpr ⟨t,rfl⟩,et.trans (he t)⟩
  · intro D hd A hA F hF
    exact (l.proj _).symm.trans ((r D hd A hA F hF G).trans
      ((Full.runR m d (l.toChart.names hd) (l.toChart.names hA) (l.toChart.names hF)).trans
        (l.runs d _ _ _).symm))
  · intro J hj W hW A hA
    exact (l.proj _).symm.trans ((w J hj W hW A hA G).trans (l.row d hj hW hA))
  · intro J hj
    exact (l.proj _).symm.trans ((a J hj G).trans
      ((Full.arraysR m d (l.toChart.names hj)).trans (l.arrays d _).symm))
  · intro J hj
    exact (l.proj _).symm.trans ((f J hj G).trans
      ((Full.familiesR m d (l.toChart.names hj)).trans (l.families d _).symm))

end IU1794.Extension.Internal.Ordinary
end
