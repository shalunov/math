import IU13BMountNearDuoSheetSlice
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

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable {e : Equipped a₀ Tree Subtype High Cap}

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5 Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

variable {Signed Lq v : M.obj}

variable {i₀ α₀ K₀ R' Y' j₀ E' F' H' l₀ r' : M.obj}

variable {ρ i' a'₀ r₀ f₀ t₀ T' G' Y₀ U' j' : M.obj}

variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) Par}
variable {e₁ : Equipped a₁ Tree Subtype High Cap}
variable (reg : Regional M δ W (M.app Tower θ) P d ρ f)

variable {μ f' z₀ P' : M.obj}

variable {r₁ : Loom.GStarRound M}

namespace Cut
open Rule5 Rule5.Scope

def FiniteCuts (N : ZFCModel.{0}) (U : N.obj) : Prop :=
  (∀ S, N.mem S U → ∀ i, N.mem i U → ∀ j, N.mem j U → ∃ D, N.mem D U ∧ Equality N U S D i j) ∧
  (∀ S, N.mem S U → ∀ i, N.mem i U → ∀ j, N.mem j U → ∃ D, N.mem D U ∧ Scope.Membership N U S D i j) ∧
  (∀ S, N.mem S U → ∀ D, N.mem D U → ∃ L, N.mem L U ∧ Minus N U S D L) ∧
  (∀ D, N.mem D U → ∀ E, N.mem E U → ∃ L, N.mem L U ∧ Meet N U D E L) ∧
  (∀ n, N.mem n U → ∀ S, N.mem S U → ∀ D, N.mem D U → ∀ i, N.mem i U →
    ∃ L, N.mem L U ∧ Project N U n S D i L)

theorem finite_cuts_code : Scope.codesIn (fun N U _ => FiniteCuts N U) :=
  Scope.changeCode
    (Scope.ciAnd (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciSome (Equality_code 3 0 2 1)))))
    (Scope.ciAnd (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciSome (Membership_code 3 0 2 1)))))
    (Scope.ciAnd (Scope.ciAll (Scope.ciAll (Scope.ciSome (Minus_code 2 1 0))))
    (Scope.ciAnd (Scope.ciAll (Scope.ciAll (Scope.ciSome (Meet_code 2 1 0))))
    (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciSome (Project_code 4 3 2 1 0))))))))))
    (fun _ _ _ => Iff.rfl)

theorem finite_cuts (lev : levels M μ V) : FiniteCuts M (M.app V μ) := by
  let Z := M.app V μ
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro S su i _ j _
    obtain ⟨D,a⟩ := M.cut S (push Z (push i (M.env j))) (fun z =>
      ∃ x, M.mem x (z 1) ∧ ∃ y, M.mem y (z 1) ∧ M.atPair (z 0) (z 2) x ∧ M.atPair (z 0) (z 3) y ∧ x = y)
      (by sets16410)
    exact ⟨D,Rule5.rank_subset_mem lev su (fun _ h => ((a _).mp h).1),fun s _ => a s⟩
  · intro S su i _ j _
    obtain ⟨D,a⟩ := M.cut S (push Z (push i (M.env j))) (fun z =>
      ∃ x, M.mem x (z 1) ∧ ∃ y, M.mem y (z 1) ∧ M.atPair (z 0) (z 2) x ∧ M.atPair (z 0) (z 3) y ∧ M.mem x y)
      (by sets16410)
    exact ⟨D,Rule5.rank_subset_mem lev su (fun _ h => ((a _).mp h).1),fun s _ => a s⟩
  · intro S su D _
    obtain ⟨L,a⟩ := M.cut S (M.env D) (fun z => ¬M.mem (z 0) (z 1)) (by sets16410)
    exact ⟨L,Rule5.rank_subset_mem lev su (fun _ h => ((a _).mp h).1),fun s _ => a s⟩
  · intro D du E _
    obtain ⟨L,a⟩ := M.cut D (M.env E) (fun z => M.mem (z 0) (z 1)) (by sets16410)
    exact ⟨L,Rule5.rank_subset_mem lev du (fun _ h => ((a _).mp h).1),fun s _ => a s⟩
  intro n _ S su D _ i _
  obtain ⟨L,a⟩ := M.cut S (push D (push n (push i (M.env Z)))) (fun z =>
    ∃ t, M.mem t (z 1) ∧ ∀ h, M.mem h (z 2) → (¬h = z 3) →
      ∃ x, M.mem x (z 4) ∧ M.atPair (z 0) h x ∧ M.atPair t h x) (by sets16410)
  exact ⟨L,Rule5.rank_subset_mem lev su (fun _ h => ((a _).mp h).1),fun s _ => a s⟩

end Cut
end NodeCode
end Policies
end Arena
end IU13B1.Neeman
