import IU13BMountReplyAdvanced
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

theorem image_map (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (am : M.mem A X) (bm : M.mem B X) (gm : M.mem G X)
    (graph : M.Map G A B) : M.Map (M.app f G) (M.app f A) (M.app f B) := by
  let row := push G (fun _ => A)
  have small : ∀ i, i < 2 → M.mem (row i) X := by
    rintro (_|i) _
    · exact gm
    exact am
  exact (transport_local (ciMap 0 1 2) el tx tp 2 row bm small).mp graph

theorem image_ordinal (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (am : M.mem A X) (ord : M.Ordinal A) : M.Ordinal (M.app f A) :=
  (transport_local (NodeCode.ordinal_code 0) el tx tp 0 (fun _ => A) am
    (fun _ _ => am)).mp ord

theorem image_entry (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (gm : M.mem G X) (pair : M.atPair G a b) : M.atPair (M.app f G) (M.app f a) (M.app f b) := by
  obtain ⟨ax,bx⟩ := cell tx gm pair
  let row := push G (fun _ => a)
  have small : ∀ i, i < 2 → M.mem (row i) X := by
    rintro (_|i) _
    · exact gm
    exact ax
  exact (transport_local (ciEntry 0 1 2) el tx tp 2 row bx small).mp pair

theorem image_mem (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (bm : M.mem b X) (ab : M.mem a b) : M.mem (M.app f a) (M.app f b) :=
  (transport_local (ciMem 0 1) el tx tp 1 (fun _ => a) bm
    (fun _ _ => tx _ bm _ ab)).mp ab

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
