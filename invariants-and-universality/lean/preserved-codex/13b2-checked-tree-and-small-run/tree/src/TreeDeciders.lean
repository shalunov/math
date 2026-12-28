import TreeMounted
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

open IU11121.Forcing IU11121.Extension Cross StemCode
namespace Reading
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}
variable {π τ ρ₀ δ₀ γ₀ : V.obj}

variable {Z : V.obj}

def Decider (V : ZFCModel.{0}) (P L Z D : V.obj) :=
  ∀ q, V.mem q D ↔ V.mem q P ∧ (V.mem q Z ∨ ∀ r, V.mem r P → V.atPair L r q → ¬V.mem r Z)

theorem dense (u : OrderOn V P L) (b : Decider V P L Z D₀) : DenseOn V P L D₀ := by
  refine ⟨fun _ m => ((b _).mp m).1,?_⟩
  intro p hp
  by_cases k : ∃ r, V.mem r P ∧ V.atPair L r p ∧ V.mem r Z
  · obtain ⟨r,m,l,w⟩ := k
    exact ⟨_,(b _).mpr ⟨m,.inl w⟩,l⟩
  exact ⟨p,(b _).mpr ⟨hp,.inr fun r m l w => k ⟨r,m,l,w⟩⟩,u.refl _ hp⟩

def Schedule (V : ZFCModel.{0}) (P L U f g S : V.obj) :=
  V.Map f V.omega (V.power P) ∧ V.Map g V.omega S ∧ Count V S ∧
  ∀ i, V.mem i V.omega → (∀ p, V.mem p (V.app f i) ↔ Bank13B2.positive V P L U i p) ∧
    Decider V P L (V.app f i) (V.app g i)

theorem schedule (V : ZFCModel.{0}) (P L U : V.obj) : ∃ f g S, Schedule V P L U f g S := by
  obtain ⟨_,h⟩ := V.relate V.omega (V.power P) (push P (push L (V.env U)))
    (fun s => ∀ p, V.mem p (s 1) ↔ Bank13B2.positive V (s 2) (s 3) (s 4) (s 0) p)
    (by unfold Bank13B2.positive; int16410)
  obtain ⟨f,m,k⟩ := select h (by
    intro i _
    obtain ⟨X,z⟩ := V.cut P (push P (push L (push U (V.env i))))
      (fun s => ∃ q, V.mem q (s 1) ∧ V.atPair (s 3) (s 4) q ∧ V.atPair (s 2) (s 0) q)
      (by int16410)
    exact ⟨X,(V.laws.power_spec _ _).mpr (fun _ n => ((z _).mp n).1),z⟩)
  obtain ⟨_,r⟩ := V.relate V.omega (V.power P) (push P (push L (V.env f)))
    (fun s => ∃ Z, V.atPair (s 4) (s 0) Z ∧ Decider V (s 2) (s 3) Z (s 1))
    (by unfold Decider; int16410)
  obtain ⟨g,l,d⟩ := select r (by
    intro i j
    obtain ⟨X,z⟩ := V.cut P (push P (push L (V.env (V.app f i))))
      (fun s => V.mem (s 0) (s 3) ∨ ∀ r, V.mem r (s 1) → V.atPair (s 2) r (s 0) → ¬ V.mem r (s 3))
      (by int16410)
    exact ⟨X,(V.laws.power_spec _ _).mpr (fun _ n => ((z _).mp n).1),_,(m.2 _ j).2,z⟩)
  obtain ⟨S,c⟩ := image_graph l
  obtain ⟨_,e,w⟩ := c (V.refl_bound V.omega)
  refine ⟨f,g,S,m,⟨l.1,fun _ j => ⟨(w _).mpr ⟨_,j,rfl⟩,(l.2 _ j).2⟩⟩,e,?_⟩
  intro i j
  obtain ⟨_,a,b⟩ := d _ j
  rw [←map_at m a] at b
  exact ⟨k _ j,b⟩
end Reading

end IU13B2.Dyadic.InternalTree
