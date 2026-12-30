import IU13BMountNearDuoSheetReaderEvenRanks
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

def FillCodes (N : ZFCModel.{0}) (U Ω Pow Raw Enc Pool Codes : N.obj) :=
  ∀ p, N.mem p Pool → ∀ c, N.mem c Raw → ∀ m, N.mem m U → p = N.ordered c m →
    ∀ n, N.mem n Ω → ∀ D, N.mem D Pow → N.Map m D Pool →
      (∀ i, N.mem i D → ∃ l, N.mem l n ∧ N.atPair Enc l i) → N.mem p Codes

theorem fillCodes_code (Ω Pow Raw Enc Pool Codes : Nat) :
    Scope.codesIn (fun N U r => FillCodes N U (r Ω) (r Pow) (r Raw) (r Enc) (r Pool) (r Codes)) := by
  exact Scope.changeCode (Scope.ciBall Pool (Scope.ciBall (Raw+1) (Scope.ciAll (Scope.ciImp (Scope.ciOrdered 2 1 0)
    (Scope.ciBall (Ω+3) (Scope.ciBall (Pow+4) (Scope.ciImp (Scope.ciMap 2 0 (Pool+5))
    (Scope.ciImp (Scope.ciBall 0 (Scope.ciBex 2 (Scope.ciEntry (Enc+7) 0 1)))
    (Scope.ciMem 4 (Codes+5)))))))))) (fun _ _ _ => Iff.rfl)

theorem fill_codes (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty) (X : M.obj) :
    FillCodes M X M.omega (M.power M.omega) a₁.rawStock a₁.enc (M.app W δ) a₁.codes := by
  intro p _ c cr m _ pm n nw D _ mm dom
  exact (a₁.prod _).mpr ⟨c,m,cr,(a₁.finite _).mpr ⟨n,D,nw,mm,dom⟩,pm⟩

theorem lift_fillCodes {Ω Pow Raw Enc Pool Codes : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Ω X) (h1 : M.mem Pow X) (h2 : M.mem Raw X) (h3 : M.mem Enc X) (h4 : M.mem Pool X) (h5 : M.mem Codes X)
    (law : FillCodes M X Ω Pow Raw Enc Pool Codes) :
    FillCodes M P (M.app f Ω) (M.app f Pow) (M.app f Raw) (M.app f Enc) (M.app f Pool) (M.app f Codes) := by
  let row : Nat → M.obj := push Ω (push Pow (push Raw (push Enc (push Pool (fun _ => Codes)))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (fun _ => h5)))))
  exact (transport_local (fillCodes_code 0 1 2 3 4 5) el tx tp 5 row h5 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
