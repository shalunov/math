import IU13BMountReplyPost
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

theorem post_code (H Ranked Posts Edges Reach Score Mid h b Z : Nat) :
    Scope.codesIn (fun N _ r => Post N (r H) (r Ranked) (r Posts) (r Edges) (r Reach)
      (r Score) (r Mid) (r h) (r b) (r Z)) := by
  refine ciChange (ciAnd (ciEntry Ranked h b) (ciAnd (ciEntry Posts h b)
    (ciAnd (ciEntry Edges Mid Z) (ciAnd (ciMem Z Reach)
    (ciAnd (ciSome (ciSome (ciAnd (ciEntry (Score+2) (Z+2) 1)
      (ciAnd (ciEntry (Score+2) (Mid+2) 0) (ciMem 1 0)))))
    (ciSome (ciAnd (ciOrdered 0 (h+1) (b+1)) (ciOrdered (Z+1) (H+1) 0)))))))) ?_
  intro N U tr r m
  constructor
  · rintro ⟨a,c,d,e,⟨i,_,j,_,zi,mj,ij⟩,t,_,eq,top⟩
    change t = N.ordered (r h) (r b) at eq
    change r Z = N.ordered (r H) t at top
    exact ⟨a,c,d,e,⟨i,j,zi,mj,ij⟩,top.trans (congrArg _ eq)⟩
  intro u
  obtain ⟨i,j,zi,mj,ij⟩ := u.lower
  have low := tr _ (m Score)
  exact ⟨u.record,u.saved,u.step,u.active,
    ⟨i,(ordered_parts tr (low _ zi)).2,j,(ordered_parts tr (low _ mj)).2,zi,mj,ij⟩,
    _,tr _ (m Posts) _ u.saved,rfl,u.pair⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
