import IU13BMountNearDuoSheetReaderTestBounded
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
def InsideRead (M : ZFCModel.{0}) (P F p q : M.obj) :=
  ∃ f, M.mem f P ∧ ∃ g, M.mem g P ∧ ∃ a, M.mem a P ∧ ∃ c, M.mem c P ∧
  ∃ S, M.mem S P ∧ ∃ B, M.mem B P ∧ p = M.ordered f a ∧ q = M.ordered g c ∧
    InsideTest M P f g S ∧ M.atPair F S B ∧ M.atPair B a c

theorem ci_inside_read (F p q : Nat) :
    Scope.codesIn (fun M P v => InsideRead M P (v F) (v p) (v q)) :=
  ciSome (ciSome (ciSome (ciSome (ciSome (ciSome (
    ciAnd (ciOrdered (p+6) 5 3) (ciAnd (ciOrdered (q+6) 4 2)
     (ciAnd (ci_test_inside 5 4 1) (ciAnd (ciEntry (F+6) 1 0) (ciEntry 0 3 2))))))))))

theorem inside_read_iff (loc : Local M P) (fp : M.mem F P) (px : M.mem p P) (qx : M.mem q P) :
    InsideRead M P F p q ↔ ShortExtenderRead M F p q false := by
  have tr := loc.trans
  constructor
  · rintro ⟨f,fx,g,gx,a,_,c,_,S,sx,B,_,rfl,rfl,h,r,s⟩
    exact ⟨f,g,a,c,S,B,rfl,rfl,(inside_test_iff loc fx gx sx).mp h,r,s⟩
  rintro ⟨f,g,a,c,S,B,rfl,rfl,h,r,s⟩
  have u := ordered_parts tr px
  have v := ordered_parts tr qx
  have sx := arg_left tr fp r
  exact ⟨f,u.1,g,v.1,a,u.2,c,v.2,S,sx,B,edge_mem tr fp r,rfl,rfl,
    (inside_test_iff loc u.1 v.1 sx).mpr h,r,s⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


