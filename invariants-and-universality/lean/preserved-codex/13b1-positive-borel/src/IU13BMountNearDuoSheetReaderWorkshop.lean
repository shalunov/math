import IU13BMountNearDuoSheetReaderIssuerReserve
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
variable {Q Q' H' b' : M.obj}

structure Workshop (M : ZFCModel.{0}) (Z Y F H τ ρ δ β C L : M.obj) : Prop where
  actual : CutRanks M Z Y F H τ ρ β C L
  below : M.mem ρ δ
  room : ∃ K, Window M Y H δ K ∧ M.mem C K ∧
      ∀ D, M.mem D C → M.sub τ D → ∀ E, M.mem E Y →
        ∀ V, LowTerms M Y τ D ρ E V → NoCofinalMap M Y V δ
  inner : ∃ α D I J, M.mem τ α ∧ M.mem α β ∧ M.mem D C ∧ M.mem τ D ∧
      RegularCut M Z α I D ∧ RegularCut M Y α J D ∧
      M.mem (M.succ α) Z ∧ M.mem (M.succ α) Y ∧ AgreeOn M Y Z τ D

theorem HeldRanks.prepare (c : HeldRanks M δ X P τ ρ β C L)
    (x : RegularCut M X b H Q) (p : RegularCut M P b' H' Q')
    (dx : M.mem δ b) (dp : M.mem δ b') (lx : Local M X) (lp : Local M P)
    (gs : GradeSupply M X M.omega δ) (rs : RegularSupply M P M.omega δ) :
    Workshop M Q Q' H H' τ ρ δ β C L := by
  have a := c.interior x p dx dp lx lp
  obtain ⟨wt,tb,br,rd,⟨ina,_⟩,_⟩ := c
  have od := rs.1.1
  have bd := od.1 _ rd _ br
  have wd := od.1 _ (od.1 _ bd _ tb) _ wt
  obtain ⟨α,ab,grade⟩ := gs _ bd ina _ tb wt
  obtain ⟨_,_,_,I,i,_⟩ := a.2.2.2.1
  obtain ⟨_,_,atC,J,j,_⟩ := a.2.2.2.2.1
  have low := x.relative_local lx (x.hist.ord.1 _ dx _ wd)
  have high := p.relative_local lp (p.hist.ord.1 _ dp _ wd)
  obtain ⟨D,law⟩ := grade_lower i j low high wt ab (grade_in grade (lx.trans _ x.inner))
  exact ⟨a,rd,rs.inside p dp lp wd rd br tb atC,α,D,I,J,grade.2.1,ab,law⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


