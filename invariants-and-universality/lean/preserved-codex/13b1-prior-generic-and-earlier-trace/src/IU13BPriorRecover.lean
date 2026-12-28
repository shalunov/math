import IU13BPriorWindow

namespace IU13B1.Prior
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

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

variable {N₀ N₁ : ZFCModel.{0}} {e : Inclusion V N₀} {I₀ : N₀.obj} 

def Separates (N : Presentation Ω') (U ρ : V.obj) :=
  ∀ x, V.mem x N.carrier → ∃ p, V.mem p U ∧ ∀ y, Ω'.valid y →
    (V.atPair ρ p y ↔ Refines Ω' y x)

theorem recover (M : Presentation Ω) (N : Presentation Ω')
    (h : Separates N U ρ) :
    ∃ τ, ∀ {G Z}, ∀ g : Generic Ω G, Generic Ω' Z →
      Pull V U ρ Z = Motion.View V U G →
      Visible (checkInclusion M g) (g.name τ) Z := by
  obtain ⟨R,r⟩ := V.relate N.carrier U (push ρ (push N.carrier (V.env N.edges)))
    (fun s => V.atPair (s 2) (s 1) (s 0) ∧ ∀ y, V.mem y (s 3) →
      V.atPair (s 2) (s 1) y → V.atPair (s 4) y (s 0)) (by int16410)
  change V.Rel _ _ R (fun x p => V.atPair ρ p x ∧ ∀ y, V.mem y N.carrier →
    V.atPair ρ p y → V.atPair N.edges y x) at r
  obtain ⟨τ,t⟩ := Sparse.represents M N.carrier R
  refine ⟨τ,?_⟩
  intro G Z g z e
  have eq : Pull V N.carrier R G = Z := by
    ext x
    constructor
    · rintro ⟨l,p,a,b⟩
      obtain ⟨_,_,_,k,w⟩ := r.1 _ b
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) w
      have v : p ∈ Pull V U ρ Z := by rw [e]; exact ⟨k,a⟩
      obtain ⟨_,y,c,d⟩ := v
      exact z.weaker _ c _ ((N.edge _ _).mp (((r.2 _ _ l k).mp b).2 y
        ((N.valid _).mpr (z.valid _ c)) d))
    intro m
    have vx := z.valid x m
    obtain ⟨p,l,k⟩ := h _ ((N.valid _).mpr vx)
    have i := (k x vx).mpr (IU11121.Forcing.self vx)
    have v : p ∈ Pull V U ρ Z := ⟨l,x,m,i⟩
    rw [e] at v
    have j := (N.valid _).mpr vx
    exact ⟨j,p,v.2,(r.2 _ _ j l).mpr ⟨i,fun y m' a => (N.edge _ _).mpr
      ((k y ((N.valid _).mp m')).mp a)⟩⟩
  rw [←eq]
  exact t g

end IU13B1.Prior
