import IU13BMountNearDuoSheetReaderLandingGraph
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
def InDiagram (M : ZFCModel.{0}) (P Ω C B Y j d ρ L l t : M.obj) :=
  M.isTrans P ∧ M.mem Ω P ∧ M.mem C P ∧ M.mem B P ∧ M.mem Y P ∧ M.mem j P ∧ M.mem d P ∧ M.mem ρ P ∧ M.mem L P ∧ M.mem l P ∧ M.mem t P ∧
    Diagram M P Ω C B Y j d ρ L l t

theorem code_diagram (_ok : DefaultEmpty M) (P Ω C B Y j d ρ L l t : Nat) :
    CodeWith M (fun q => InDiagram M (q P) (q Ω) (q C) (q B) (q Y) (q j) (q d) (q ρ) (q L) (q l) (q t)) := by
  obtain ⟨φ,law⟩ := diagram_code 0 1 2 3 4 5 6 7 8 9
  let ι := (push Ω (push C (push B (push Y (push j (push d (push ρ (push L (push l (push t (fun _ => Ω)))))))))))
  have sat := from_formula (code_class_sat M φ P ι)
  have base : CodeWith M (fun q => M.isTrans (q P) ∧ M.mem (q Ω) (q P) ∧ M.mem (q C) (q P) ∧ M.mem (q B) (q P) ∧ M.mem (q Y) (q P) ∧ M.mem (q j) (q P) ∧ M.mem (q d) (q P) ∧ M.mem (q ρ) (q P) ∧ M.mem (q L) (q P) ∧ M.mem (q l) (q P) ∧ M.mem (q t) (q P)) := by
    playcode _ok
  apply (base.both sat).congr
  intro q
  have conv (a : M.isTrans (q P) ∧ M.mem (q Ω) (q P) ∧ M.mem (q C) (q P) ∧ M.mem (q B) (q P) ∧ M.mem (q Y) (q P) ∧ M.mem (q j) (q P) ∧ M.mem (q d) (q P) ∧ M.mem (q ρ) (q P) ∧ M.mem (q L) (q P) ∧ M.mem (q l) (q P) ∧ M.mem (q t) (q P)) :
      Loom.sharpClassSat M.mem (fun x => M.mem x (q P)) (q ∘ ι) φ ↔
        Diagram M (q P) (q Ω) (q C) (q B) (q Y) (q j) (q d) (q ρ) (q L) (q l) (q t) := by
    apply law M (q P) a.1 (q ∘ ι)
    obtain ⟨_,hΩ,hC,hB,hY,hj,hd,hρ,hL,hl,ht⟩ := a
    rintro (_|_|_|_|_|_|_|_|_|_|n)
    · exact hΩ
    · exact hC
    · exact hB
    · exact hY
    · exact hj
    · exact hd
    · exact hρ
    · exact hL
    · exact hl
    · exact ht
    · exact hΩ
  constructor
  · rintro ⟨a,b⟩
    have c := (conv a).mp b
    obtain ⟨t,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := a
    exact ⟨t,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,c⟩
  rintro ⟨t,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,c⟩
  exact ⟨⟨t,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩,(conv ⟨t,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩).mpr c⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
