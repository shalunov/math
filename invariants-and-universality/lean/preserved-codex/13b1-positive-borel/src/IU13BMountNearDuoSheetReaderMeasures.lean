import IU13BMountNearDuoSheetReaderProbe
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}

def Measures (N : ZFCModel.{0}) (U Zero One Ω δ Rank Sats Var Stamp PowerP Child Masks EncName namedδ z o K c n : N.obj) :=
  ∀ d, N.mem d δ → ∀ β, N.mem β U → ∀ η, N.mem η U → ∀ Ht, N.mem Ht U →
    ∀ S, N.mem S U → ∀ g, N.mem g U →
    η = N.succ β → N.mem δ β → N.atPair Rank η Ht → N.atPair Sats η S →
    N.Map g Ω Ht → Probe N z o K c d S g →
    PowerAt N Ht Ω Zero One Zero Var Stamp n d PowerP Child Masks EncName namedδ δ g

theorem measures_code (Zero One Ω δ Rank Sats Var Stamp PowerP Child Masks EncName namedδ z o K c n : Nat) :
    Scope.codesIn (fun N U r => Measures N U (r Zero) (r One) (r Ω) (r δ) (r Rank) (r Sats) (r Var) (r Stamp) (r PowerP) (r Child) (r Masks) (r EncName) (r namedδ) (r z) (r o) (r K) (r c) (r n)) := by
  exact Scope.changeCode (Scope.ciBall δ (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciImp (next_code 4 3)
    (Scope.ciImp (Scope.ciMem (δ+6) 4)
    (Scope.ciImp (Scope.ciEntry (Rank+6) 3 2)
    (Scope.ciImp (Scope.ciEntry (Sats+6) 3 1)
    (Scope.ciImp (Scope.ciMap 0 (Ω+6) 2)
    (Scope.ciImp (probe_code (z+6) (o+6) (K+6) (c+6) 5 1 0)
    (powerAt_code 2 (Ω+6) (Zero+6) (One+6) (Zero+6) (Var+6) (Stamp+6) (n+6) 5 (PowerP+6) (Child+6) (Masks+6) (EncName+6) (namedδ+6) (δ+6) 0))))))))))))) (fun _ _ _ => Iff.rfl)

theorem measures (qw : M.mem q M.omega) (cpl : Coupled a₁ q c (tuning a₁ q) run_test) :
    Measures M Z M.empty M.one M.omega δ Tower a₁.sats a₁.var (M.app W M.omega)
      (M.power a₁.PP) (Frame.child M) (Frame.masks M) a₁.enc a₁.main
      (M.app a₁.enc M.empty) (M.app a₁.enc M.one) (tuning a₁ q) c (M.succ q) := by
  intro d dd β _ η _ Ht _ S _ g _ eq db rank sat gm probe
  subst η
  have bt := (pair_domain a₁.lev.1.choose_spec rank).1
  rw [←map_at a₁.lev.1.choose_spec rank] at gm ⊢
  rw [←map_at a₁.satMap sat] at probe
  have dv := a₁.stages.ordinals a₁.inc.1.1 (at_top _ _) _ dd
  obtain ⟨A,_,slots,hit⟩ := (cpl.2 _ bt (below_top db) _ dv _ gm).mp probe
  obtain ⟨t,tu,prior,last,bound⟩ := run_test_iff.mp hit
  refine power_at a₁ bt db dd (M.laws.infinity.1.2 _ qw) gm ⟨t,tu,?_,bound⟩
  intro i iq
  rcases (M.mem_succ _ _).mp iq with hi|rfl
  · exact prior i hi _ (gm.2 i (M.omega_ord.1 _ qw _ hi)).1 (slots i hi)
  exact last
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
