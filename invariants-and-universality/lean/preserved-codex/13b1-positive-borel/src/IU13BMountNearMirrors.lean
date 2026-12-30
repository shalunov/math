import IU13BMountNearPair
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

def Mirrors (N : ZFCModel.{0}) (Z Ω R Sat L Pay T Γ ν β k : N.obj) :=
  ∀ a X, N.atPair T a X → N.Map X k Γ → ∀ u, Live N Z Ω R Sat L Pay T k X u ν →
    Live N Z Ω R Sat L Pay T k X u β

theorem mirrors_code (Z Ω R Sat L Pay T Γ ν β k : Nat) :
    Scope.codesIn (fun N _ r => Mirrors N (r Z) (r Ω) (r R) (r Sat) (r L) (r Pay) (r T) (r Γ) (r ν) (r β) (r k)) := by
  refine Scope.ciChange (Scope.ciAll (Scope.ciAll (Scope.ciImp (Scope.ciEntry (T+2) 1 0)
    (Scope.ciImp (Scope.ciMap 0 (k+2) (Γ+2)) (Scope.ciAll (Scope.ciImp
      (live_code (Z+3) (Ω+3) (R+3) (Sat+3) (L+3) (Pay+3) (T+3) (k+3) 1 0 (ν+3))
      (live_code (Z+3) (Ω+3) (R+3) (Sat+3) (L+3) (Pay+3) (T+3) (k+3) 1 0 (β+3)))))))) ?_
  intro N U tr r m
  constructor
  · intro h a X hit vm u row
    obtain ⟨ax,vx⟩ := ordered_parts tr (tr _ (m T) _ hit)
    have keep := row
    obtain ⟨_,_,_,_,_,_,_,_,_,lc,_⟩ := keep
    exact h a ax X vx hit vm u (ordered_parts tr (tr _ (m L) _ lc)).1 row
  exact fun h a _ X _ hit vm u _ => h a X hit vm u

theorem lift_mirrors {Z Ω R Sat L Pay T Γ ν β k : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Z X) (h1 : M.mem Ω X) (h2 : M.mem R X) (h3 : M.mem Sat X) (h4 : M.mem L X) (h5 : M.mem Pay X) (h6 : M.mem T X) (h7 : M.mem Γ X) (h8 : M.mem ν X) (h9 : M.mem β X) (h10 : M.mem k X)
    (law : Mirrors M Z Ω R Sat L Pay T Γ ν β k) :
    Mirrors M (M.app f Z) (M.app f Ω) (M.app f R) (M.app f Sat) (M.app f L) (M.app f Pay) (M.app f T) (M.app f Γ) (M.app f ν) (M.app f β) (M.app f k) := by
  let row : Nat → M.obj := push Z (push Ω (push R (push Sat (push L (push Pay (push T (push Γ (push ν (push β (fun _ => k))))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (push_read h9 (fun _ => h10))))))))))
  exact (transport_local (mirrors_code 0 1 2 3 4 5 6 7 8 9 10) el tx tp 10 row h10 (fun i _ => valid i)).mp law

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
