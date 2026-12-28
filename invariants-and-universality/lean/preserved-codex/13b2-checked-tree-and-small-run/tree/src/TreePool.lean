import TreeLocalLaw
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

def Single (V : ZFCModel.{0}) (ψ : Formula) (P E w b R : V.obj) :=
  ∃ i j, Checked V P w i ∧ Checked V P b j ∧ Mixed V ψ P E i j R

def Pool (V : ZFCModel.{0}) (ψ : Formula) (P E w b B R : V.obj) :=
  (∃ y, V.mem y B ∧ Single V ψ P E w b y) ∧
  ∀ z, V.mem z R ↔ ∃ y, V.mem y B ∧ Single V ψ P E w b y ∧ V.mem z y

theorem singleF (ψ : Formula) (P E w b R : Nat) :
    Uniform (fun M s => Single M ψ (s P) (s E) (s w) (s b) (s R)) := by
  unfold Single
  repeat first | apply mixF | apply checkedF | apply con | apply exF

theorem dSingle (V : ZFCModel.{0}) (ψ : Formula) (P E w b R : Nat) :
    V.D (fun s => Single V ψ (s P) (s E) (s w) (s b) (s R)) := by
  obtain ⟨_,h⟩ := singleF ψ P E w b R
  exact ⟨_,h V⟩

theorem poolF (ψ : Formula) (P E w b B R : Nat) :
    Uniform (fun M s => Pool M ψ (s P) (s E) (s w) (s b) (s B) (s R)) := by
  unfold Pool
  repeat first | apply singleF | apply memF | apply cond | apply con | apply exF | apply allF

theorem pooled {O : IU11121.Forcing.Order V.toSets} (Z : Presentation O)
    {G : Set V.obj} (h : Generic O G) {ψ : Formula}
    (d : Pool V ψ Z.carrier Z.edges V.omega V.empty B R)
    (t : (extension Z h).obj)
    (ok : ∀ i j y, Checked V Z.carrier V.omega i → Checked V Z.carrier V.empty j →
      Mixed V ψ Z.carrier Z.edges i j y → h.name y = t) : h.name R = t := by
  apply (extension Z h).laws.ext
  intro u
  change h.mem u (h.name R) ↔ h.mem u t
  constructor
  · intro v
    obtain ⟨x,p,g,e,rfl⟩ := (h.members _ _).mp v
    obtain ⟨y,_,⟨_,_,o,z,m⟩,l⟩ := (d.2 _).mp e
    rw [←ok _ _ y o z m]
    exact (h.members _ _).mpr ⟨_,_,g,l,rfl⟩
  obtain ⟨y,b,i,j,o,z,m⟩ := d.1
  rw [←ok i j y o z m]
  intro v
  obtain ⟨x,p,g,e,rfl⟩ := (h.members _ _).mp v
  exact (h.members _ _).mpr ⟨_,_,g,(d.2 _).mpr ⟨_,b,⟨_,_,o,z,m⟩,e⟩,rfl⟩

def ClosedOrder (V : ZFCModel.{0}) (ψ : Formula) (w b : V.obj) :=
  ∀ P E, Presented V P E → ∀ B R, Pool V ψ P E w b B R →
    ∀ p x y t, V.mem p P → test V E R p x y → test V E R p y t → test V E R p x t

theorem closedF (ψ : Formula) :
    Uniform (fun M s => ClosedOrder M ψ (s 0) (s 1)) := by
  unfold ClosedOrder Presented test
  repeat first | apply poolF | apply argF | apply entryF | apply memF | apply con | apply allF
               | apply toF
end SyntaxAll

end IU13B2.Dyadic.InternalTree
