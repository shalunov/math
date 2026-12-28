import IU4102SwapClassPatch

namespace IU4102.Native
open IU4103 IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W k c c' σ τ b d b' d' r s : V} {priv priv' : Prop}

private def ProjectsExchange (c σ r s : V) :=
  ∀ x y p q, val σ x y → Exchange r s p q → (val c p x ↔ val c q y)

private theorem ProjectsExchange.respects
    (one : ProjectsExchange c σ r s) (two : ProjectsExchange c' τ r s) :
    RowRespects σ τ (SharedIndex c c') (SharedIndex c c') := by
  intro x y z t xy zt
  constructor
  · rintro ⟨p,px,pz⟩
    obtain ⟨q,pq⟩ := Exchange.supply r s p
    exact ⟨q,(one _ _ _ _ xy pq).mp px,(two _ _ _ _ zt pq).mp pz⟩
  rintro ⟨q,qy,qt⟩
  obtain ⟨p,qp⟩ := Exchange.supply r s q
  exact ⟨p,(one _ _ _ _ xy qp.rev).mpr qy,(two _ _ _ _ zt qp.rev).mpr qt⟩

private theorem sharedProjects (sh : SharedLabels w a L W k c priv)
    (rb : val c r b) (sd : val c s d) (sw : ∀ x y, val σ x y → Exchange b d x y) :
    ProjectsExchange c σ r s := by
  intro x y p q xy pq
  constructor
  · intro px
    obtain ⟨u,qu,xu⟩ := sh.exchangeImage rb sd px pq
    exact xu.deterministic (sw _ _ xy) ▸ qu
  intro qy
  obtain ⟨u,pu,yu⟩ := sh.exchangeImage rb sd qy pq.rev
  exact yu.deterministic (sw _ _ xy).rev ▸ pu

private theorem privateProjects (nb : ¬ Incident c b) (nd : ¬ Incident c d)
    (sw : ∀ x y, val σ x y → Exchange b d x y) : ProjectsExchange c σ b b := by
  intro x y p q xy pq
  cases pq.diagonal
  rcases sw _ _ xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,rfl⟩
  · exact iff_of_false (fun h => nb ⟨_,h⟩) (fun h => nd ⟨_,h⟩)
  · exact iff_of_false (fun h => nd ⟨_,h⟩) (fun h => nb ⟨_,h⟩)
  exact Iff.rfl
variable {p₀ p₁ q₀ q₁ e₀ e₁ f : V}
private theorem splitPatch (one : ProjectsExchange c σ r s) (two : ProjectsExchange c' τ r s)
    (fixed : ∀ x y, val f x y → x = y) :
    PatchRespects c c' p₀ p₁ q₀ q₁ e₀ e₁ σ τ f f f f :=
  ⟨one.respects two,one.respects one,two.respects two,
    RowRespects.stationary fixed,RowRespects.stationary fixed,RowRespects.stationary fixed,
    RowRespects.stationary fixed,RowRespects.stationary fixed,RowRespects.stationary fixed,
    RowRespects.stationary fixed⟩

theorem splitSharedPatch (sh : SharedLabels w a L W k c priv)
    (sh' : SharedLabels w a L W k c' priv')
    (one : SharedIndex c c' b b') (two : SharedIndex c c' d d')
    (sw : ∀ x y, val σ x y → Exchange b d x y)
    (sw' : ∀ x y, val τ x y → Exchange b' d' x y)
    (fixed : ∀ x y, val f x y → x = y) :
    PatchRespects c c' p₀ p₁ q₀ q₁ e₀ e₁ σ τ f f f f := by
  obtain ⟨r,rb,rb'⟩ := one
  obtain ⟨s,sd,sd'⟩ := two
  exact splitPatch (sharedProjects sh rb sd sw) (sharedProjects sh' rb' sd' sw') fixed

theorem splitPrivatePatch (nb : ¬ Incident c b) (nd : ¬ Incident c d)
    (sw : ∀ x y, val σ x y → Exchange b d x y)
    (fixed : ∀ x y, val f x y → x = y) :
    PatchRespects c c' p₀ p₁ q₀ q₁ e₀ e₁ σ f f f f f := by
  refine splitPatch (privateProjects nb nd sw) ?_ fixed
  intro x y p q xy pq
  rw [fixed _ _ xy,pq.diagonal]

theorem siblingExchange (H : ZF V) (bw : b ∈ w) (dw : d ∈ w)
    (sib : Siblings w a L W k b d) :
    ∃ σ, SameFibreRow w a L W k σ ∧ val σ b d ∧ ∀ x y, val σ x y → Exchange b d x y := by
  obtain ⟨σ,perm,sw⟩ := exchange H bw dw
  refine ⟨σ,⟨perm,?_⟩,(sw b d).mpr ⟨bw,.inl ⟨rfl,rfl⟩⟩,fun x y xy => ((sw _ _).mp xy).2⟩
  intro x y xy
  rcases ((sw _ _).mp xy).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,rfl⟩
  · exact sib
  · exact sib.symm
  exact Siblings.refl

#print axioms splitSharedPatch
#print axioms splitPrivatePatch
#print axioms siblingExchange
end IU4102.Native
