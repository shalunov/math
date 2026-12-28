import IU13BSupportPoint

namespace IU13B1.Supports
open IU13B1.Hulls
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
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}


variable {h : V.obj}

theorem same_word (M : Presentation Ω) (N : Presentation Ω')
    (g : Generic Ω G) (z : Generic Ω' Z)
    (e : Inclusion (extension M g) (extension N z))
    (u : ∀ x, e.j ((checkInclusion M g).j x) = (checkInclusion N z).j x)
    (m : real (extension M g) (g.name σ)) (n : real (extension N z) (z.name ν))
    (r : ∀ i, V.mem i V.omega →
      (g.mem (check M g i) (g.name σ) ↔ z.mem (check N z i) (z.name ν))) :
    e.j (g.name σ) = z.name ν := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨j,hj,bad⟩ := Sparse.differs (real_image e m) n fail
  obtain ⟨i,hi,rfl⟩ := (Reading.digit (checkInclusion N z) _).mp hj
  apply bad
  rw [←u]
  refine (e.mem ((checkInclusion M g).j i) (g.name σ)).trans ?_
  rw [u]
  exact r i hi

theorem admissible (M : Presentation Ω) (N : Presentation Ω')
    (g : Generic Ω G) (z : Generic Ω' Z)
    (e : Inclusion (extension M g) (extension N z))
    (u : ∀ x, e.j ((checkInclusion M g).j x) = (checkInclusion N z).j x)
    (m : real (extension M g) (g.name σ))
    (p : Pairing V h) (a : Admits N z h ν)
    (v : e.j (g.name σ) = z.name ν) :
    Admits M g h σ := by
  let j := checkInclusion M g
  obtain ⟨_,pt,W,rep⟩ := a
  have z₀ := V.laws.infinity.1.1
  have z₂ := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ z₀)
  have t : (extension M g).mem (j.j V.empty) (extension M g).omega :=
    (Reading.digit j _).mpr ⟨_,z₀,rfl⟩
  have s : (extension M g).mem (j.j (V.succ V.one)) (extension M g).omega :=
    (Reading.digit j _).mpr ⟨_,z₂,rfl⟩
  refine ⟨m,code_down e (W' := W) (pairing_image j p) t s t ?_ ?_⟩
  · simp only [u,v]
    exact pt
  simp only [u,v]
  exact rep

end IU13B1.Supports
