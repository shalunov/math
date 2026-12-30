import IU13BMountNearDuoSheetReaderGround
import IU13BMountNearDuoSheetReaderLift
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
structure Cert (M : ZFCModel.{0}) (T A H C Pay Marks k w : M.obj) : Prop where
  registered : M.mem w T
  arity : M.atPair A w (M.succ (M.succ k))
  high : M.atPair H w (M.succ k)
  cap : M.atPair C w (M.succ k)
  blank : NativeGstar.ActualPayloadNode M Pay Marks w M.empty M.empty

def Ledger (M : ZFCModel.{0}) (T A H C Pay Marks Tape n : M.obj) :=
  ∀ i, M.mem i n → ∃ r : Loom.GStarRound M,
    M.atPair Tape i (Loom.packet r) ∧ Cert M T A H C Pay Marks r.k r.w

def GroundLedger (p₀ : Policy e₁ Clock νH) (h n : M.obj) :=
  Ledger M e₁.atoms.types e₁.atoms.arity e₁.atoms.high e₁.atoms.cap e₁.payload a₁.marks
    (M.app p₀.book.Tape h) n

def ImageCert (e₁ : Equipped a₁ Tree Subtype High Cap) (f k w : M.obj) :=
  Cert M (M.app f e₁.atoms.types) (M.app f e₁.atoms.arity)
    (M.app f e₁.atoms.high) (M.app f e₁.atoms.cap)
    (M.app f e₁.payload) (M.app f a₁.marks) k w

def ImageLedger (p₀ : Policy e₁ Clock νH) (f y n : M.obj) :=
  Ledger M (M.app f e₁.atoms.types) (M.app f e₁.atoms.arity)
    (M.app f e₁.atoms.high) (M.app f e₁.atoms.cap)
    (M.app f e₁.payload) (M.app f a₁.marks) (M.app (M.app f p₀.book.Tape) y) n

theorem latest_cert (leg : Loom.GStarI (shiftedAtoms e₁ f) (shiftAnswer M f r₁ w))
    (node : (shiftedAtoms e₁ f).node w M.empty M.empty) : ImageCert e₁ f r₁.k w :=
  ⟨leg.1,leg.2.1,leg.2.2.2.1,leg.2.2.2.2,node⟩

theorem blank_image (m : AtCut e₁ d u R Z P f) (marks : M.mem a₁.marks Z)
    (wt : M.mem w e₁.atoms.types) (eq : M.app f w = w)
    (node : NativeGstar.ActualPayloadNode M e₁.payload a₁.marks w M.empty M.empty) :
    NativeGstar.ActualPayloadNode M (M.app f e₁.payload) (M.app f a₁.marks) w M.empty M.empty := by
  obtain ⟨c,mark,inside⟩ := node
  have mz := (cell m.source marks mark).1
  have cz := (cell m.source marks mark).2
  have mk := image_entry m.arrow m.source m.target marks mark
  rw [image_ordered m.arrow m.source m.target mz,(m.nat M.laws.infinity.1.1).2] at mk
  have v := val_at e₁.pm wt
  obtain ⟨wz,az⟩ := cell m.source m.pay v.1
  have shifted : Val M (M.app f e₁.payload) (M.app f w) (M.app f (M.app e₁.payload w)) :=
    (transport_local (val_code 0 1 2) m.arrow m.source m.target 2
      (push e₁.payload (fun _ => w)) az (fun i _ => push_read m.pay (fun _ => wz) i)).mp v
  rw [eq] at shifted
  exact ⟨_,mk,by rw [shifted.read]; exact (m.arrow.mem_iff cz az).mpr inside⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
