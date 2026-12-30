import IU13BMountNearUniversal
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

def ScopeArgs {Y : Type} (Ω Zero One Par Var Stamp t q d PowerP Child Masks EncName namedδ δ : Y) : Nat → Y :=
  push Ω (push Zero (push One (push Par (push Var (push Stamp (push t (push q (push d (push PowerP (push Child (push Masks (push EncName (push namedδ (fun _ => δ))))))))))))))

def Scan (N : ZFCModel.{0}) (φ : Formula)
    (U Ω Zero One Par Var Stamp q d PowerP Child Masks EncName namedδ δ g : N.obj) :=
  ∃ t, N.mem t U ∧
    sharpClassSat N.mem (fun x => N.mem x U) (ScopeArgs Ω Zero One Par Var Stamp t q d PowerP Child Masks EncName namedδ δ) φ ∧
    ∀ i, N.mem i q → ∃ x, N.atPair g i x ∧ Retained N U Stamp Zero One t i x

theorem scan_D (N : ZFCModel.{0}) (φ : Formula)
    (U Ω Zero One Par Var Stamp q d PowerP Child Masks EncName namedδ δ g : Nat) :
    N.D (fun s => Scan N φ (s U) (s Ω) (s Zero) (s One) (s Par) (s Var) (s Stamp) (s q) (s d)
      (s PowerP) (s Child) (s Masks) (s EncName) (s namedδ) (s δ) (s g)) := by
  unfold Scan
  apply D.some
  apply D.both (D.atom N 0 (U+1))
  apply D.both
  · let r := ScopeArgs (Ω+1) (Zero+1) (One+1) (Par+1) (Var+1) (Stamp+1) 0 (q+1) (d+1) (PowerP+1) (Child+1) (Masks+1) (EncName+1) (namedδ+1) (δ+1)
    apply (local_separation N φ (U+1) r).congr
    intro s
    apply iff_of_eq
    congr 1
    funext n
    rcases n with (_|_|_|_|_|_|_|_|_|_|_|_|_|_|n) <;> rfl
  unfold Retained ScopedTaggedRead ScopedTaggedSlot
  sets16410

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
