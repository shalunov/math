import CohenAssembly.Programs
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenAssembly
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}

/-- One internal dense code works for all four program indices. For each
generic input one internal small code covers every exception at once. -/
theorem hidden_base (ad : AD M) (B : Real M) :
    ∃ D, Dense D ∧ ∀ G, AllOpen D G →
      ∃ E, Small E ∧ ∀ r, ¬AllOpen E r → ∀ V s,
        TLe V (join (join B G) r) →
        TLe s (join (join B G) r) →
        MartinLof (jump (jump V)) s →
        TLe (join B G) (join V s) →
        TLe G (join (jump (jump V)) B) := by
  obtain ⟨D,d,g⟩ := diffuse_residual B ad
  refine ⟨D,d,?_⟩
  intro G z
  obtain ⟨E,t,h⟩ := exceptional_small ad (g G z)
  refine ⟨E,t,?_⟩
  intro r v V s a b rnd c
  obtain ⟨i,u⟩ := program_of_le a
  obtain ⟨j,p⟩ := program_of_le b
  obtain ⟨e,w⟩ := program_of_le ((join_l _ _).trans c)
  obtain ⟨f,q⟩ := program_of_le ((join_r _ _).trans c)
  apply Classical.byContradiction
  intro l
  apply v
  apply h
  refine ⟨cp e (cp f (cp i j)),?_⟩
  simp only [programBad,lo_cp,hi_cp]
  exact ⟨V,s,u,p,w,q,rnd,l⟩

end CohenAssembly
