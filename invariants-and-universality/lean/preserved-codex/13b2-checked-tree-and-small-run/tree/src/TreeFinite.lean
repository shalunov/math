import TreeAmbient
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

namespace Basis
variable (h : Basis V U)
include h

theorem nat (e : V.mem n V.omega) : V.mem n U := h.transitive _ h.omega _ e

theorem finite (e : V.sub A U) (p : FiniteSet V A) : V.mem A U :=
  closed_finite (h.nat V.laws.infinity.1.1) (fun _ _ a b => h.adjoin a b) e p

theorem bits (e : V.mem n V.omega) (p : V.sub x n) : V.mem x U :=
  h.finite (fun _ r => h.nat (small e _ (p _ r))) (finite_of_le (sub_bound p) e)

theorem stem (valid : StemCode.ValidStems W S) (s₀ : V.mem s S) : V.mem s U := by
  obtain ⟨_,r,_,_⟩ := StemCode.rounded_bank W
  obtain ⟨d,p⟩ := StemCode.valid_sub valid r s₀
  apply h.finite _ p
  intro z hz
  obtain ⟨_,_,_,_,rfl,i,k,u,v⟩ := (r _).mp (d _ hz)
  exact h.ordered (h.nat i) (h.ordered (h.nat k) (h.ordered (h.bits k u) (h.bits i v)))

theorem map (a : V.mem A U) (n : FiniteSet V A) (g : V.Map u A B)
    (e : ∀ i, V.mem i A → V.mem (V.app u i) U) : V.mem u U := by
  refine h.finite ?_ ?_
  · intro z hz
    obtain ⟨i,p,rfl⟩ := g.1 _ hz
    exact h.ordered (h.transitive _ a _ p) (e _ p)
  obtain ⟨m,hm,k⟩ := n
  obtain ⟨R,d⟩ := V.relate u A (V.env A)
    (fun z => ∃ y, z 0 = V.ordered (z 1) y) (by int16410)
  change V.Rel u A R (fun x y => ∃ z, x = V.ordered y z) at d
  apply finite_of_le (ZFCModel.trans (disjoint_codes d ?_ ?_) (small_of_equinum k)) hm
  · intro x p
    obtain ⟨_,q,l⟩ := g.1 _ p
    exact ⟨_,q,_,l⟩
  rintro _ _ i b c _ ⟨y,rfl⟩ ⟨z,rfl⟩
  exact congrArg (V.ordered i) ((map_at g (x := i) (y := y) b).symm.trans (map_at g c))

theorem vector (a : V.mem m V.omega) (b : V.mem w V.omega)
    (g : V.Map u m X) (p : Pad V w u) : V.mem u U :=
  h.map (h.nat a) (finite_of_le (V.refl_bound _) a) g
    (fun i r => h.bits b (p _ _ (g.2 i r).2))

theorem node (valid : StemCode.ValidStems W S)
    (p : Node V V.omega X S a f B₀ z) : V.mem z U := by
  obtain ⟨_,_,_,_,_,_,rfl,g⟩ := p
  exact h.ordered (h.ordered (h.stem valid g.stem) (h.nat g.arity))
    (h.ordered (h.ordered (h.nat g.level) (h.nat g.width))
      (h.ordered (h.vector g.arity g.width g.inputs g.padX) (h.vector g.arity g.width g.labels g.padY)))
end Basis

end IU13B2.Dyadic.InternalTree
