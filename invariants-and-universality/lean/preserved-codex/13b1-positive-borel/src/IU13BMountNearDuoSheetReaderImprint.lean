import IU13BMountNearDuoSheetReaderStretchInaccessible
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

def Imprint (N : ZFCModel.{0}) (U Z Ω R Sats Lang Pay Catalog Tree Γ k ν η ar δ Types Dom Ar z₀ z₁ K c : N.obj) :=
  ∀ A, N.mem A U → N.Map A k Γ →
    ∀ y, N.mem y U → ∀ v, N.mem v Tree → v = N.ordered y A →
    ∀ w, N.mem w Types → ∀ ξ, N.mem ξ δ → N.atPair Dom w ξ → N.atPair Ar w ar →
    ∀ D, N.mem D U → LowerRecord N Z Ω R Sats Lang Pay Catalog Tree k A ν η w ξ D ar →
      Carries N z₀ z₁ K c ξ D

theorem imprint_code (Z Ω R Sats Lang Pay Catalog Tree Γ k ν η ar δ Types Dom Ar z₀ z₁ K c : Nat) :
    Scope.codesIn (fun N U r => Imprint N U (r Z) (r Ω) (r R) (r Sats) (r Lang) (r Pay) (r Catalog) (r Tree) (r Γ) (r k) (r ν) (r η) (r ar) (r δ) (r Types) (r Dom) (r Ar) (r z₀) (r z₁) (r K) (r c)) := by
  exact Scope.changeCode (Scope.ciAll (Scope.ciImp (Scope.ciMap 0 (k+1) (Γ+1))
    (Scope.ciAll (Scope.ciBall (Tree+2) (Scope.ciImp (Scope.ciOrdered 0 1 2)
    (Scope.ciBall (Types+3) (Scope.ciBall (δ+4) (Scope.ciImp (Scope.ciEntry (Dom+5) 1 0)
    (Scope.ciImp (Scope.ciEntry (Ar+5) 1 (ar+5))
    (Scope.ciAll (Scope.ciImp (lowerRecord_code (Z+6) (Ω+6) (R+6) (Sats+6) (Lang+6) (Pay+6) (Catalog+6) (Tree+6) (k+6) 5 (ν+6) (η+6) 2 1 0 (ar+6))
    (carries_code (z₀+6) (z₁+6) (K+6) (c+6) 1 0)))))))))))) (fun _ _ _ => Iff.rfl)

theorem lift_imprint {Z Ω R Sats Lang Pay Catalog Tree Γ k ν η ar δ Types Dom Ar z₀ z₁ K c : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Z X) (h1 : M.mem Ω X) (h2 : M.mem R X) (h3 : M.mem Sats X) (h4 : M.mem Lang X) (h5 : M.mem Pay X) (h6 : M.mem Catalog X) (h7 : M.mem Tree X) (h8 : M.mem Γ X) (h9 : M.mem k X) (h10 : M.mem ν X) (h11 : M.mem η X) (h12 : M.mem ar X) (h13 : M.mem δ X) (h14 : M.mem Types X) (h15 : M.mem Dom X) (h16 : M.mem Ar X) (h17 : M.mem z₀ X) (h18 : M.mem z₁ X) (h19 : M.mem K X) (h20 : M.mem c X)
    (law : Imprint M X Z Ω R Sats Lang Pay Catalog Tree Γ k ν η ar δ Types Dom Ar z₀ z₁ K c) :
    Imprint M P (M.app f Z) (M.app f Ω) (M.app f R) (M.app f Sats) (M.app f Lang) (M.app f Pay) (M.app f Catalog) (M.app f Tree) (M.app f Γ) (M.app f k) (M.app f ν) (M.app f η) (M.app f ar) (M.app f δ) (M.app f Types) (M.app f Dom) (M.app f Ar) (M.app f z₀) (M.app f z₁) (M.app f K) (M.app f c) := by
  let row : Nat → M.obj := push Z (push Ω (push R (push Sats (push Lang (push Pay (push Catalog (push Tree (push Γ (push k (push ν (push η (push ar (push δ (push Types (push Dom (push Ar (push z₀ (push z₁ (push K (fun _ => c))))))))))))))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (push_read h9 (push_read h10 (push_read h11 (push_read h12 (push_read h13 (push_read h14 (push_read h15 (push_read h16 (push_read h17 (push_read h18 (push_read h19 (fun _ => h20))))))))))))))))))))
  exact (transport_local (imprint_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20) el tx tp 20 row h20 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
