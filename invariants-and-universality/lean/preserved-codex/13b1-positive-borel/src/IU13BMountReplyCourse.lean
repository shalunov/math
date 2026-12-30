import IU13BMountReplyPostCode
import IU13BMountReplyPacket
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

def PostLaw (N : ZFCModel.{0}) (R Filter High Cap q n l k t u b s H Ranked Posts Edges Reach Score Mid h : N.obj) : Prop :=
  ∀ v, N.mem v R → N.atPair Filter v u → N.atPair High v q → N.atPair Cap v q →
    ∃ B Z, PacketAt N B n l k t u v b s ∧ Post N H Ranked Posts Edges Reach Score Mid h B Z

theorem law_code (R Filter High Cap q n l k t u b s H Ranked Posts Edges Reach Score Mid h : Nat) :
    Scope.codesIn (fun N _ r => PostLaw N (r R) (r Filter) (r High) (r Cap) (r q) (r n) (r l) (r k) (r t) (r u) (r b) (r s) (r H) (r Ranked) (r Posts) (r Edges) (r Reach) (r Score) (r Mid) (r h)) := by
  refine ciChange (ciBall R (ciImp (ciEntry (Filter+1) 0 (u+1))
    (ciImp (ciEntry (High+1) 0 (q+1)) (ciImp (ciEntry (Cap+1) 0 (q+1))
    (ciSome (ciSome (ciAnd (packet_code 1 (n+3) (l+3) (k+3) (t+3) (u+3) 2 (b+3) (s+3))
      (post_code (H+3) (Ranked+3) (Posts+3) (Edges+3) (Reach+3) (Score+3) (Mid+3) (h+3) 1 0)))))))) ?_
  intro N U tr r m
  constructor
  · intro law v vr a e c
    obtain ⟨B,_,Z,_,packet,ok⟩ := law v vr a e c
    exact ⟨B,Z,packet,ok⟩
  intro law v vr a e c
  obtain ⟨B,Z,packet,ok⟩ := law v vr a e c
  exact ⟨B,(ordered_parts tr (tr _ (m Ranked) _ ok.record)).2,
    Z,tr _ (m Reach) _ ok.active,packet,ok⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
