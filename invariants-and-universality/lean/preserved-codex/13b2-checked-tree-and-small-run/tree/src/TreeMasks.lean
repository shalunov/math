import TreeRestricted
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

def Short (V : ZFCModel.{0}) (a p q : V.obj) :=
  ∃ x, V.mem x a ∧ Bank13B2.Prefix V p x q

structure Masks (V : ZFCModel.{0}) (P L a b π X Y Z : V.obj) : Prop where
  sets : V.mem X (C V) ∧ V.mem Y (C V) ∧ V.mem Z (C V)
  carrier : ∀ i, V.mem i V.omega → (V.mem i X ↔ V.mem (V.app b i) P)
  edge : ∀ i j, V.mem i V.omega → V.mem j V.omega →
    (Bit V π Y i j ↔ V.atPair L (V.app b i) (V.app b j))
  prior : ∀ i j, V.mem i V.omega → V.mem j V.omega →
    (Bit V π Z i j ↔ Short V a (V.app b i) (V.app b j))

theorem mask_rel (k : Grid V π) (m : V.Map b V.omega A)
    (z : V.obj) (P : V.obj → V.obj → V.obj → Prop) (h : ∀ i j l, V.D (fun s => P (s i) (s j) (s l))) :
    ∃ Z, V.mem Z (C V) ∧ ∀ i j, V.mem i V.omega → V.mem j V.omega →
      (Bit V π Z i j ↔ P z (V.app b i) (V.app b j)) := by
  obtain ⟨Z,r⟩ := V.cut V.omega (push π (push b (V.env z))) (fun s =>
    ∃ i j p q, Address V (s 1) i j (s 0) ∧ V.atPair (s 2) i p ∧ V.atPair (s 2) j q ∧ P (s 3) p q)
    (by unfold Address; repeat first | apply h | apply D.orderedEq | apply D.atPair | apply D.both | apply D.some)
  refine ⟨_,(V.laws.power_spec _ _).mpr (fun _ e => ((r _).mp e).1),?_⟩
  intro i j u v
  constructor
  · rintro ⟨n,w,x⟩
    obtain ⟨_,_,p,q,d,l,t,e⟩ := ((r _).mp w).2
    obtain ⟨rfl,rfl⟩ := k.unique x d
    rw [←map_at m l,←map_at m t] at e
    exact e
  intro e
  obtain ⟨n,w,x⟩ := k.total u v
  exact ⟨_,(r _).mpr ⟨w,i,j,_,_,x,(m.2 _ u).2,(m.2 _ v).2,e⟩,x⟩
end Reading

end IU13B2.Dyadic.InternalTree
