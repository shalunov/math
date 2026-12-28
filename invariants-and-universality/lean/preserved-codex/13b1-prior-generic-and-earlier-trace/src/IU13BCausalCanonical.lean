import IU13BCausalGeneric

namespace IU13B1.Causal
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

open IU13B1.Supports
variable {i c m w : V.obj}
variable {δ : Rule}
variable {o : V.obj}

theorem product_up {E : ZFCModel.{0}} (e : Inclusion V E) (m : V.Product D A K) :
    E.Product (e.j D) (e.j A) (e.j K) := by
  intro x
  rw [e.members]
  constructor
  · rintro ⟨z,h,rfl⟩
    obtain ⟨i,v,y,u,rfl⟩ := (m _).mp h
    exact ⟨_,_,(e.mem _ _).mpr y,(e.mem _ _).mpr u,e.ordered _ _⟩
  rintro ⟨i,v,y,u,rfl⟩
  obtain ⟨_,t,rfl⟩ := (e.members _ _).mp y
  obtain ⟨_,q,rfl⟩ := (e.members _ _).mp u
  exact ⟨_,(m _).mpr ⟨_,_,t,q,rfl⟩,e.ordered _ _⟩

theorem Chart.unique (d : V.Ordinal D) (m : V.Product D A K)
    (h : Chart V F o P W f j D K B) (c : Chart V F o P W f j D K U) : B = U := by
  obtain ⟨a,q,b⟩ := h
  obtain ⟨r,w,u⟩ := c
  have s : Solves V program a K D U := ⟨u.1,fun i z v l =>
    (u.2 _ z _ l).trans ((compute w).trans (compute q).symm)⟩
  apply V.laws.ext
  intro z
  by_cases e : V.mem z K
  · obtain ⟨i,v,y,_,rfl⟩ := (m _).mp e
    exact compare (causal V a D K) d b d.1 s d.1 y y y v
  exact ⟨fun h => (e (b.1 _ h)).elim,fun h => (e (s.1 _ h)).elim⟩

theorem canonical (d : V.Ordinal D) (m : V.Product D A K)
    (r : ∀ z, V.mem z B ↔ V.mem z K ∧ Marked V F o P W f j D K z) :
    Chart V F o P W f j D K B := by
  obtain ⟨X,h⟩ := chart d F o P W f j K
  suffices B = X from this.symm ▸ h
  apply V.laws.ext
  intro z
  rw [r]
  constructor
  · rintro ⟨_,Y,u,y⟩
    rwa [u.unique d m h] at y
  intro l
  refine ⟨?_,X,h,l⟩
  obtain ⟨_,_,k⟩ := h
  exact k.1 _ l

end IU13B1.Causal
