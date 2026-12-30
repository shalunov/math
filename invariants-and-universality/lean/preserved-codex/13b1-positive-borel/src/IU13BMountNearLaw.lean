import IU13BMountNearAction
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

def Law (N : ZFCModel.{0}) (Z Ω R Sat L Pay T Γ ν k s t V Pool Types mark : N.obj) :=
  ∀ v, N.mem v Pool → N.mem v Types → ∀ B, N.atPair Pay v B → N.mem mark B →
    Continues N Z Ω R Sat L Pay T Γ ν k s t V v

theorem law_code (Z Ω R Sat L Pay T Γ ν k s t V Pool Types mark : Nat) :
    Scope.codesIn (fun N _ r => Law N (r Z) (r Ω) (r R) (r Sat) (r L) (r Pay) (r T)
      (r Γ) (r ν) (r k) (r s) (r t) (r V) (r Pool) (r Types) (r mark)) := by
  refine Scope.ciChange (Scope.ciBall Pool (Scope.ciImp (Scope.ciMem 0 (Types+1)) (Scope.ciAll
    (Scope.ciImp (Scope.ciEntry (Pay+2) 1 0) (Scope.ciImp (Scope.ciMem (mark+2) 0)
      (continues_code (Z+2) (Ω+2) (R+2) (Sat+2) (L+2) (Pay+2) (T+2) (Γ+2) (ν+2) (k+2)
        (s+2) (t+2) (V+2) 1)))))) ?_
  intro N U tr r m
  exact ⟨fun a v vp vt B h hit => a _ vp vt B (ordered_parts tr (tr _ (m Pay) _ h)).2 h hit,
    fun a v vp vt B _ h hit => a v vp vt B h hit⟩

theorem lift_law {Z Ω R Sat L Pay T Γ ν k s t V Bank Types mark : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Z X) (h1 : M.mem Ω X) (h2 : M.mem R X) (h3 : M.mem Sat X) (h4 : M.mem L X) (h5 : M.mem Pay X) (h6 : M.mem T X) (h7 : M.mem Γ X) (h8 : M.mem ν X) (h9 : M.mem k X) (h10 : M.mem s X) (h11 : M.mem t X) (h12 : M.mem V X) (h13 : M.mem Bank X) (h14 : M.mem Types X) (h15 : M.mem mark X)
    (law : Law M Z Ω R Sat L Pay T Γ ν k s t V Bank Types mark) :
    Law M (M.app f Z) (M.app f Ω) (M.app f R) (M.app f Sat) (M.app f L) (M.app f Pay) (M.app f T) (M.app f Γ) (M.app f ν) (M.app f k) (M.app f s) (M.app f t) (M.app f V) (M.app f Bank) (M.app f Types) (M.app f mark) := by
  let row : Nat → M.obj := push Z (push Ω (push R (push Sat (push L (push Pay (push T (push Γ (push ν (push k (push s (push t (push V (push Bank (push Types (fun _ => mark)))))))))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (push_read h9 (push_read h10 (push_read h11 (push_read h12 (push_read h13 (push_read h14 (fun _ => h15)))))))))))))))
  exact (transport_local (law_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15) el tx tp 15 row h15 (fun i _ => valid i)).mp law

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
