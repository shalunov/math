import IU13BMountNearDuoSheetReaderTracePrefix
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

def ConsistentInputs (N : ZFCModel.{0}) (U Hist Tape Inputs : N.obj) :=
  ∀ h, N.mem h Hist → ∀ y, N.mem y Hist → ∀ A, N.mem A U → ∀ B, N.mem B U →
    ∀ x, N.mem x U → ∀ z, N.mem z U →
    N.atPair Tape h A → N.atPair Tape y B → N.atPair Inputs h x → N.atPair Inputs y z →
    N.sub A B → N.sub x z

theorem consistentinputs_code (Hist Tape Inputs : Nat) :
    Scope.codesIn (fun N U r => ConsistentInputs N U (r Hist) (r Tape) (r Inputs)) := by
  exact Scope.changeCode (Scope.ciBall Hist (Scope.ciBall (Hist+1) (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciAll (Scope.ciImp (Scope.ciEntry (Tape+6) 5 3)
    (Scope.ciImp (Scope.ciEntry (Tape+6) 4 2)
    (Scope.ciImp (Scope.ciEntry (Inputs+6) 5 1)
    (Scope.ciImp (Scope.ciEntry (Inputs+6) 4 0)
    (Scope.ciImp (Scope.ciSub 3 2)
    (Scope.ciSub 1 0)))))))))))) (fun _ _ _ => Iff.rfl)
theorem lift_consistentinputs {Hist Tape Inputs : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Hist X) (h1 : M.mem Tape X) (h2 : M.mem Inputs X)
    (law : ConsistentInputs M X Hist Tape Inputs) :
    ConsistentInputs M P (M.app f Hist) (M.app f Tape) (M.app f Inputs) := by
  let row : Nat → M.obj := push Hist (push Tape (fun _ => Inputs))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (fun _ => h2))
  exact (transport_local (consistentinputs_code 0 1 2) el tx tp 2 row h2 (fun i _ => valid i)).mp law

theorem consistent_source (p₀ : Policy e₁ Clock νH) :
    ConsistentInputs M X p₀.book.H p₀.book.Tape p₀.book.Inputs := by
  intro h hh y yy A _ B _ x _ z _ ha yb hx yz sub
  have t := p₀.scheme.mount.tape
  have i := p₀.scheme.mount.inputs
  rw [←map_at i hx,←map_at i yz]
  rw [←map_at t ha,←map_at t yb] at sub
  exact trace_prefix hh yy sub

theorem consistent_image (m : AtCut e₁ d u R Z P h)
    (o : Data p₀ I₀ E₀ Z) (rows : PolicyRows p₀ Z)
    (aa : M.mem a (M.app h p₀.book.H)) (bb : M.mem b (M.app h p₀.book.H))
    (sub : M.sub (M.app (M.app h p₀.book.Tape) a) (M.app (M.app h p₀.book.Tape) b)) :
    M.sub (M.app (M.app h p₀.book.Inputs) a) (M.app (M.app h p₀.book.Inputs) b) := by
  have up := lift_consistentinputs m.arrow m.source m.target o.d18 rows.tape o.d17 (consistent_source p₀)
  have t := image_map m.arrow m.source m.target o.d18 rows.tapes rows.tape p₀.scheme.mount.tape
  have i := image_map m.arrow m.source m.target o.d18 rows.inputs o.d17 p₀.scheme.mount.inputs
  have tt := (m.arrow.1.2 _ rows.tapes).1
  have ii := (m.arrow.1.2 _ rows.inputs).1
  exact up _ aa _ bb _ (m.target _ tt _ (t.2 _ aa).1) _ (m.target _ tt _ (t.2 _ bb).1)
    _ (m.target _ ii _ (i.2 _ aa).1) _ (m.target _ ii _ (i.2 _ bb).1)
    (t.2 _ aa).2 (t.2 _ bb).2 (i.2 _ aa).2 (i.2 _ bb).2 sub

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
