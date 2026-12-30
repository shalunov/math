import IU13BMountPolicyCodeExternalBit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {μ ν D₀ D₁ νL νH Worlds Lang Payload : M.obj}

/-- A stationary argument is unnecessary here. The cofinality test is
internal, including the simultaneous choice of all proposed bounds. -/
theorem unbounded_value (reg : M.Cofinality θ θ) (wt : M.mem M.omega θ)
    (small : M.mem μ θ) (number : M.Map d C μ) (inj : M.InjOn d C)
    (paint : M.Map f θ C) :
    ∃ z, M.mem z C ∧ ∀ b, M.mem b θ → ∃ i, M.mem i θ ∧ M.mem b i ∧ M.atPair f i z := by
  obtain ⟨R,r⟩ := M.relate μ θ (push f (M.env d))
    (fun s => ∀ i z, M.atPair (s 2) i z → M.atPair (s 3) z (s 0) → ¬M.mem (s 1) i) (by sets16410)
  change M.Rel μ θ R (fun j b => ∀ i z, M.atPair f i z → M.atPair d z j → ¬M.mem b i) at r
  by_contra no
  have tot j (_ : M.mem j μ) :
      ∃ b, M.mem b θ ∧ ∀ i z, M.atPair f i z → M.atPair d z j → ¬M.mem b i := by
    by_cases use : ∃ z, M.atPair d z j
    · obtain ⟨z,dz⟩ := use
      have zc := (pair_domain number dz).1
      by_contra miss
      refine no ⟨z,zc,?_⟩
      intro b bt
      by_contra low
      refine miss ⟨b,bt,?_⟩
      intro i y p t bi
      have eq := inj _ _ (pair_domain number t).1 zc ((map_at number t).trans (map_at number dz).symm)
      exact low ⟨_,(pair_domain paint p).1,bi,eq ▸ p⟩
    exact ⟨_,wt,fun _ _ _ dz => (use ⟨_,dz⟩).elim⟩
  obtain ⟨g,m,c⟩ := select r tot
  apply reg.2.2 _ small
  refine ⟨g,m,?_⟩
  intro i it
  obtain ⟨zc,iz⟩ := paint.2 _ it
  obtain ⟨jt,zj⟩ := number.2 _ zc
  refine ⟨_,jt,?_⟩
  rcases reg.1.1.2.2 i _ it (m.2 _ jt).1 with h|h|h
  · exact .inl h
  · exact .inr h
  exact (c _ jt _ _ iz zj h).elim

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
