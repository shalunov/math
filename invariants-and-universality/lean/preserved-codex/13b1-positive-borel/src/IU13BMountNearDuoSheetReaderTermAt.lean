import IU13BMountNearDuoSheetReaderAppGraph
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
def TermAt (M : ZFCModel.{0}) (a : (Nat → M.obj) → M.obj) : Prop :=
  ∀ (ι : Nat → Nat) (j : Nat), M.D (fun s => s j = a (fun i => s (ι i)))

variable {a' b' : (Nat → M.obj) → M.obj}
theorem term_var (M : ZFCModel.{0}) (i : Nat) : TermAt M (fun s => s i) :=
  fun ι j => D.equal M j (ι i)

theorem TermAt.shift (a : TermAt M a') (σ : Nat → Nat) :
    TermAt M (fun s => a' (fun i => s (σ i))) :=
  fun ι j => a (fun i => ι (σ i)) j

theorem TermAt.bind (a : TermAt M a') (Q : (Nat → M.obj) → M.obj → Prop)
    (test : M.D (fun s => Q (fun i => s (i+1)) (s 0))) :
    M.D (fun s => Q s (a' s)) := by
  have expr : M.D (fun s => ∃ x, x = a' s ∧ Q s x) :=
    D.some (R := fun s x => x = a' s ∧ Q s x) ((a Nat.succ 0).both test)
  exact expr.congr fun s => ⟨by rintro ⟨_,rfl,h⟩;exact h,fun h => ⟨_,rfl,h⟩⟩

theorem TermAt.binary (a : TermAt M a') (b : TermAt M b')
    (op : M.obj → M.obj → M.obj)
    (test : ∀ i j k : Nat, M.D (fun s => s i = op (s j) (s k))) :
    TermAt M (fun s => op (a' s) (b' s)) := by
  intro ι i
  apply (a.shift ι).bind (fun s x => s i = op x (b' (fun j => s (ι j))))
  exact (b.shift (fun j => ι j + 1)).bind (fun s y => s (i+1) = op (s 0) y) (test (i+2) 1 0)

theorem TermAt.unary (a : TermAt M a') (op : M.obj → M.obj)
    (test : ∀ i j : Nat, M.D (fun s => s i = op (s j))) :
    TermAt M (fun s => op (a' s)) := by
  intro ι i
  exact (a.shift ι).bind (fun s x => s i = op x) (test (i+1) 0)

theorem TermAt.relation (a : TermAt M a') (b : TermAt M b')
    (rel : M.obj → M.obj → Prop)
    (test : ∀ i j : Nat, M.D (fun s => rel (s i) (s j))) :
    M.D (fun s => rel (a' s) (b' s)) := by
  apply a.bind (fun s x => rel x (b' s))
  exact (b.shift Nat.succ).bind (fun s y => rel (s 0) y) (test 1 0)

theorem TermAt.eq (a : TermAt M a') (b : TermAt M b') :
    M.D (fun s => a' s = b' s) := a.relation b Eq (D.equal M)

theorem TermAt.mem (a : TermAt M a') (b : TermAt M b') :
    M.D (fun s => M.mem (a' s) (b' s)) := a.relation b M.mem (D.atom M)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

