import IU13BMountNearDuoSheetReaderIssuedLanding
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
open Calculus
def Pushed (M : ZFCModel.{0}) (P f x y : M.obj) :=
  ∃ i, M.mem i P ∧ M.mem i x ∧ graphIn M P f i y

theorem pushed_adm (M : ZFCModel.{0}) :
    Adm M (fun Z v => ∃ f, M.mem f Z ∧ ∃ x, M.mem x Z ∧
      OrderedIn M Z (v 2) f x ∧ Pushed M Z f x (v 4)) := by
  have a := ordered_test M 2 0 1 (by decide) (by decide) (by decide)
  have g := graphIn_adm M 0 3 4 (by decide) (by decide) (by decide)
  exact ((a.and (((member M 3 1).and g).some 3)).some 1).some 0

theorem pushed_test (M : ZFCModel.{0}) :
    AdmittedTest M (fun P f x z => ∀ y, M.mem y P → (M.mem y z ↔ Pushed M P f x y)) := by
  have g := graphIn_adm M 2 1 0 (by decide) (by decide) (by decide)
  exact ((member M 0 5).iff (((member M 1 4).and g).some 1)).all 0

theorem pushed_exists (p : Local M P) (bp : M.mem b P) (fp : M.mem f P) (xp : M.mem x P)
    (m : M.Map f A b) :
    ∃ z, M.mem z P ∧ M.sub z b ∧ ∀ y, M.mem y P → (M.mem y z ↔ Pushed M P f x y) := by
  have t := p.ordered fp xp
  obtain ⟨z,zp,r⟩ := p.sep bp t
    (fun Z q y => ∃ f, M.mem f Z ∧ ∃ x, M.mem x Z ∧ OrderedIn M Z q f x ∧ Pushed M Z f x y)
    (pushed_adm M)
  refine ⟨z,zp,fun _ h => ((r _).mp h).1,?_⟩
  intro y yp
  rw [r]
  constructor
  · rintro ⟨_,_,a,_,d,e,u⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans t a d).mp e)
    exact u
  intro h
  obtain ⟨i,ip,ix,edge⟩ := h
  exact ⟨(pair_domain m ((graphIn_iff p.trans fp ip yp).mp edge)).2,
    _,fp,_,xp,(ordered_in_iff p.trans t fp xp).mpr rfl,i,ip,ix,edge⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


