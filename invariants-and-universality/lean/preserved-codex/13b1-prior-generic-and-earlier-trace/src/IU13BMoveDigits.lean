import IU13BMoveGraph

namespace IU13B1.Motion
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}

variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}

variable {A₀ : Stock V} {w m h i c e C' a' p' q' : V.obj} {yes : Bool} {θ : Formula}

variable (o : Desk A₀ T X P Q S)
variable (m₀ : Frame A₀ P Q C' E)


/-- Transport every raw digit-incidence table along the very same relation
as the interpreted names. Partial rows and empty tables are allowed. -/
theorem transport (M : Presentation Ω) (C' σ U : V.obj) :
    ∃ τ, ∀ {G}, ∀ g : Generic Ω G, real (extension M g) (g.name τ) ∧
      ∀ i, V.mem i V.omega → (g.mem (check M g i) (g.name τ) ↔
        Bank13B2.read V (Pull V C' σ G) U i) := by
  obtain ⟨D,h⟩ := V.relate V.omega M.carrier (push C' (push U (V.env σ)))
    (fun e => ∃ p, V.mem p (e 2) ∧ V.atPair (e 3) (e 0) p ∧ V.atPair (e 4) p (e 1))
    (by int16410)
  obtain ⟨τ,v⟩ := Hulls.spells M D
  refine ⟨τ,fun g => ⟨(v g).1,?_⟩⟩
  intro i hi
  rw [(v g).2 i hi]
  constructor
  · rintro ⟨p,y,r⟩
    obtain ⟨a,m,q,k⟩ := (h.2 _ _ hi ((M.valid _).mpr (g.valid _ y))).mp r
    exact ⟨a,⟨m,p,y,k⟩,q⟩
  rintro ⟨a,⟨m,p,y,k⟩,q⟩
  exact ⟨p,y,(h.2 _ _ hi ((M.valid _).mpr (g.valid _ y))).mpr ⟨a,m,q,k⟩⟩

theorem restrict_pull (h : V.sub C' X) (k : Pull V X σ Z = G) :
    Pull V C' σ Z = View V C' G := by
  subst G
  ext p
  exact ⟨fun j => ⟨j.1,h _ j.1,j.2⟩,fun j => ⟨j.1,j.2.2⟩⟩

end IU13B1.Motion
