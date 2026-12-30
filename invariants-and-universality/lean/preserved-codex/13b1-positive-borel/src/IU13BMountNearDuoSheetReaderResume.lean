import IU13BMountNearDuoSheetReaderArchiveOdd
import IU13BMountNearDuoSheetReaderImprint
import IU13BMountNearDuoSheetReaderShiftNode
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
def Resume (N : ZFCModel.{0}) (U Z Ω R Sats Lang Pay Catalog Tree Γ j ν η ar δ Types z₀ K c k s t m : N.obj) :=
  ∀ H, N.mem H U → N.Map H j Γ → ∀ w, N.mem w Types → ∀ ξ, N.mem ξ δ →
  ∀ D, N.mem D U → LowerRecord N Z Ω R Sats Lang Pay Catalog Tree j H ν η w ξ D ar →
  ∀ B, N.mem B U → WideRank N U ξ B → ∀ A, N.mem A U → Column N B c z₀ K D A →
    Law N Z Ω R Sats Lang Pay Tree Γ ν k s t H A Types m

theorem resume_code (Z Ω R Sats Lang Pay Catalog Tree Γ j ν η ar δ Types z₀ K c k s t m : Nat) :
    Scope.codesIn (fun N U r => Resume N U (r Z) (r Ω) (r R) (r Sats) (r Lang) (r Pay) (r Catalog) (r Tree) (r Γ) (r j) (r ν) (r η) (r ar) (r δ) (r Types) (r z₀) (r K) (r c) (r k) (r s) (r t) (r m)) := by
  exact Scope.changeCode (Scope.ciAll (Scope.ciImp (Scope.ciMap 0 (j+1) (Γ+1))
    (Scope.ciBall (Types+1) (Scope.ciBall (δ+2) (Scope.ciAll (Scope.ciImp
    (lowerRecord_code (Z+4) (Ω+4) (R+4) (Sats+4) (Lang+4) (Pay+4) (Catalog+4) (Tree+4) (j+4) 3 (ν+4) (η+4) 2 1 0 (ar+4))
    (Scope.ciAll (Scope.ciImp (wide_code 2 0) (Scope.ciAll (Scope.ciImp
    (column_code 1 (c+6) (z₀+6) (K+6) 2 0)
    (law_code (Z+6) (Ω+6) (R+6) (Sats+6) (Lang+6) (Pay+6) (Tree+6) (Γ+6) (ν+6) (k+6) (s+6) (t+6) 5 0 (Types+6) (m+6)))))))))))) (fun _ _ _ => Iff.rfl)

theorem lift_resume {Z Ω R Sats Lang Pay Catalog Tree Γ j ν η ar δ Types z₀ K c k s t m : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Z X) (h1 : M.mem Ω X) (h2 : M.mem R X) (h3 : M.mem Sats X) (h4 : M.mem Lang X) (h5 : M.mem Pay X) (h6 : M.mem Catalog X) (h7 : M.mem Tree X) (h8 : M.mem Γ X) (h9 : M.mem j X) (h10 : M.mem ν X) (h11 : M.mem η X) (h12 : M.mem ar X) (h13 : M.mem δ X) (h14 : M.mem Types X) (h15 : M.mem z₀ X) (h16 : M.mem K X) (h17 : M.mem c X) (h18 : M.mem k X) (h19 : M.mem s X) (h20 : M.mem t X) (h21 : M.mem m X)
    (law : Resume M X Z Ω R Sats Lang Pay Catalog Tree Γ j ν η ar δ Types z₀ K c k s t m) :
    Resume M P (M.app f Z) (M.app f Ω) (M.app f R) (M.app f Sats) (M.app f Lang) (M.app f Pay) (M.app f Catalog) (M.app f Tree) (M.app f Γ) (M.app f j) (M.app f ν) (M.app f η) (M.app f ar) (M.app f δ) (M.app f Types) (M.app f z₀) (M.app f K) (M.app f c) (M.app f k) (M.app f s) (M.app f t) (M.app f m) := by
  let row : Nat → M.obj := push Z (push Ω (push R (push Sats (push Lang (push Pay (push Catalog (push Tree (push Γ (push j (push ν (push η (push ar (push δ (push Types (push z₀ (push K (push c (push k (push s (push t (fun _ => m)))))))))))))))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (push_read h9 (push_read h10 (push_read h11 (push_read h12 (push_read h13 (push_read h14 (push_read h15 (push_read h16 (push_read h17 (push_read h18 (push_read h19 (push_read h20 (fun _ => h21)))))))))))))))))))))
  exact (transport_local (resume_code 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21) el tx tp 21 row h21 (fun i _ => valid i)).mp law
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

