import IU13BMountNearDuoSheetReaderSelected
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

def RootLaw (N : ZFCModel.{0}) (U Zero Ω Rank Sats Lang Pay Root Tree ν : N.obj) :=
  ∀ u, N.mem u Root → ∀ B, N.mem B U → N.atPair Pay u B → ∀ c, N.mem c B →
    Live N Zero Ω Rank Sats Lang Pay Tree Zero Zero u ν

theorem rootLaw_code (Zero Ω Rank Sats Lang Pay Root Tree ν : Nat) :
    Scope.codesIn (fun N U r => RootLaw N U (r Zero) (r Ω) (r Rank) (r Sats) (r Lang) (r Pay) (r Root) (r Tree) (r ν)) := by
  exact Scope.changeCode (Scope.ciBall Root (Scope.ciAll (Scope.ciImp (Scope.ciEntry (Pay+2) 1 0)
    (Scope.ciBall 0 (live_code (Zero+3) (Ω+3) (Rank+3) (Sats+3) (Lang+3) (Pay+3) (Tree+3) (Zero+3) (Zero+3) 2 (ν+3)))))) (fun _ _ _ => Iff.rfl)

theorem root_source (e₁ : Equipped a₁ Tree Subtype High Cap) :
    RootLaw M Z M.empty M.omega Tower a₁.sats e₁.lang e₁.payload e₁.atoms.root Tree νL := by
  intro u root B _ pair c cb
  obtain ⟨_,_,_,_,_,_,f,eq,rr,st,la,pa,_,fm,tr,top,truth⟩ := (e₁.root _).mp root
  have hit := (map_at e₁.pm pair).symm.trans (map_at e₁.pm pa)
  exact ⟨_,_,_,_,_,f,eq,rr,st,la,pa,fm,
    slots_iff.mpr ⟨tr,fun _ _ h => (M.laws.empty_spec _ h).elim,top⟩,truth,c,hit ▸ cb⟩

theorem lift_rootLaw {Zero Ω Rank Sats Lang Pay Root Tree ν : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Zero X) (h1 : M.mem Ω X) (h2 : M.mem Rank X) (h3 : M.mem Sats X) (h4 : M.mem Lang X) (h5 : M.mem Pay X) (h6 : M.mem Root X) (h7 : M.mem Tree X) (h8 : M.mem ν X)
    (law : RootLaw M X Zero Ω Rank Sats Lang Pay Root Tree ν) :
    RootLaw M P (M.app f Zero) (M.app f Ω) (M.app f Rank) (M.app f Sats) (M.app f Lang) (M.app f Pay) (M.app f Root) (M.app f Tree) (M.app f ν) := by
  let row : Nat → M.obj := push Zero (push Ω (push Rank (push Sats (push Lang (push Pay (push Root (push Tree (fun _ => ν))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (fun _ => h8))))))))
  exact (transport_local (rootLaw_code 0 1 2 3 4 5 6 7 8) el tx tp 8 row h8 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
