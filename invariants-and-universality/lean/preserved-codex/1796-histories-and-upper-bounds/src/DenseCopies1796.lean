import NormDensity1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G E J : GroupCode M) {Q R S A d e σ θ τ f g w T U p P a : M.obj}

def DenseCopies (Q R S f g w σ θ d e P a : M.obj) :=
  ∀ (J : GroupCode M) ρ α n, NormSpace J Q R f g w ρ n → Definite J Q n →
    DensityLE J n M.K → SignedAction J Q R S ρ α →
    (∃ h, LinearCopy J G R ρ σ n d h) →
    ∃ i, LinearCopy J E S α θ n e i ∧ ∀ x y, M.mem x J.carrier → M.mem y J.carrier →
      M.app e (difference E (M.app i x) (M.app i y)) = M.app n (difference J x y) ∧
      (MidpointTest E e f P θ (M.ordered M.empty a) (M.app i x) (M.app i y) ↔
        MidpointTest J n f P ρ a x y)

theorem mapped_pair {ρ α n i : M.obj} (s : SignedAction J Q R S ρ α)
    (r : SignedLine M Q R S) (v : LinearCopy J E S α θ n e i)
    (ha : M.mem a R) (f P : M.obj) {x y : M.obj} (hx : M.mem x J.carrier)
    (hy : M.mem y J.carrier) :
    MidpointTest E e f P θ (M.ordered M.empty a) (M.app i x) (M.app i y) ↔
      MidpointTest J n f P ρ a x y := by
  rw [v.midpoint J E s.action ((r _).mpr (.inl ⟨a,ha,rfl⟩)) hx hy f P]
  unfold MidpointTest
  rw [s.pos _ _ ha (product_mem J hx hy),s.pos _ _ ha (product_mem J hx (inverse_mem J hy))]

/-- The output tests the law on each embedded pair, without asserting
    that unrelated pairs of points are contained in one input. -/
theorem Compressed.dense (h : Compressed G Q R S A f g w σ d) (cp : M.CountablePower M.K)
    (r : SignedLine M Q R S) (ha : M.mem a R) (P : M.obj) :
    ∃ E : GroupCode M, ∃ τ θ e t z, M.AtMost E.carrier M.K ∧
      NormSpace E Q R f g w τ e ∧ Definite E Q e ∧ SignedAction E Q R S τ θ ∧
      (∀ b x, M.mem b S → M.mem x E.carrier →
        M.app e (joinVal M θ b x) = joinVal M g (M.app A b) (M.app e x)) ∧
      CutComplete E e ∧ LocalNorm E Q R f e t z ∧ Metrizable E t ∧
      WeightLE E t M.K ∧ DensityLE E e M.K ∧ DenseCopies G E Q R S f g w σ θ d e P a := by
  obtain ⟨E,τ,θ,e,t,z,sz,n,de,s,l,c,m,v,b,_,u⟩ := h
  refine ⟨E,τ,θ,e,t,z,sz,n,de,s,l,c,m,v,b,density_of_size E n.norm sz,?_⟩
  intro J ρ α d' h' sep k signed input
  obtain ⟨i,j,w⟩ := u J ρ α d' (density_size J cp h'.norm sep h'.abelian k) h'.action signed sep input
  exact ⟨i,j,fun x y hx hy => ⟨w _ _ hx hy,mapped_pair E J signed r j ha f P hx hy⟩⟩

end IU1796.History
