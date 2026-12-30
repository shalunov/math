import IU13BMountNearDuoSheetReaderRankSpaces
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}

theorem image_sides (e : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (ax : M.mem A X) (bx : M.mem B X) (rx : M.mem R X)
    (s : ∀ u v, M.atPair R u v → M.mem u A ∧ M.mem v B) (h : M.atPair (M.app j R) a b) :
    M.mem a (M.app j A) ∧ M.mem b (M.app j B) := by
  have adm : Adm M (fun W p => ∀ u, M.mem u W → ∀ v, M.mem v W →
      graphIn M W (p 0) u v → M.mem u (p 1) ∧ M.mem v (p 2)) := by
    have edge := graphIn_adm_wide M 12 0 3 4 (by decide) (by decide) (by decide)
    refine ((edge.imp ((Emb.member M 3 1).and (Emb.member M 4 2))).all 4 |>.all 3).congr ?_
    intro Z p
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  have moved := (e.transfer3 adm rx ax bx).mp (fun i ix x hx g =>
    s i x ((graphIn_iff tx rx ix hx).mp g))
  have yr := (e.1.2 _ rx).1
  obtain ⟨ay,by'⟩ := ordered_parts ty (ty _ yr _ h)
  exact moved _ ay _ by' ((graphIn_iff ty yr ay by').mpr h)

theorem image_single (e : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (rx : M.mem R X) (s : ∀ u v w, M.atPair R u v → M.atPair R u w → v = w)
    (h : M.atPair (M.app j R) a b) (k : M.atPair (M.app j R) a c) : b = c := by
  have adm : Adm M (fun W p => ∀ u, M.mem u W → ∀ v, M.mem v W → ∀ w, M.mem w W →
      graphIn M W (p 0) u v → graphIn M W (p 0) u w → v = w) := by
    have first := graphIn_adm_wide M 12 0 3 4 (by decide) (by decide) (by decide)
    have last := graphIn_adm_wide M 12 0 3 5 (by decide) (by decide) (by decide)
    refine (((first.imp (last.imp (Emb.equal M 4 5))).all 5 |>.all 4) |>.all 3).congr ?_
    intro Z p
    simp (disch := decide) only [Function.update_self,Function.update_of_ne]
  have moved := (e.transfer3 adm rx rx rx).mp (fun i ix x hx y hy g l =>
    s i x y ((graphIn_iff tx rx ix hx).mp g) ((graphIn_iff tx rx ix hy).mp l))
  have yr := (e.1.2 _ rx).1
  obtain ⟨ay,by'⟩ := ordered_parts ty (ty _ yr _ h)
  have cy := (ordered_parts ty (ty _ yr _ k)).2
  exact moved _ ay _ by' _ cy ((graphIn_iff ty yr ay by').mpr h) ((graphIn_iff ty yr ay cy).mpr k)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

