import IU13BMountReplyImages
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
variable {r₂ : Loom.GStarRound M} {h' s' y' flag : M.obj}

theorem Advanced.drop (adv : Advanced p₀ h₀ r₁ f P w flag y' x y)
    (turn : Turn p₀ h₀ r₁) (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (fix : Still M f r₁) (bx : Holds p₀ h₀ r₁ X) (lm : M.mem p₀.labels X) :
    M.mem (M.app (M.app f p₀.score) (ready M y)) (M.app f (M.app p₀.score (ready M h₀))) := by
  have rank := p₀.scheme.policies.ranked
  have ord := image_ordinal el tx tp lm rank.1
  have score := rank.2.2.1.map
  have fscore := image_map el tx tp bx.m16 lm bx.m17 score
  have pre := (score.2 _ turn.active).2
  have first := (score.2 _ turn.issued).2
  have down := image_mem el tx tp (cell tx bx.m17 pre).2 turn.decrease
  have post := image_entry el tx tp bx.m17 first
  rw [middle (w := w) el tx tp fix bx] at post
  obtain ⟨i,j,pi,mj,ij⟩ := adv.posted.lower
  obtain ⟨u,v,wu,pv,uv⟩ := adv.decrease
  have lower := ord_mem ord (pair_domain fscore (image_entry el tx tp bx.m17 pre)).2
  rw [← map_at fscore mj,← map_at fscore pi] at ij
  rw [← map_at fscore post] at down
  rw [← map_at fscore wu,← map_at fscore pv] at uv
  exact lower.1 _ (lower.1 _ down _ ij) _ uv

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
