import IU13BMountNearDuoSheetReaderCodeBinders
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
def TermWith (M : ZFCModel.{0}) (a : (Nat → M.obj) → M.obj) : Prop :=
  ∀ (ι : Nat → Nat) (j : Nat), CodeWith M (fun s => s j = a (fun i => s (ι i)))

variable {a' b' : (Nat → M.obj) → M.obj}
theorem param_var (M : ZFCModel.{0}) (i : Nat) : TermWith M (fun s => s i) :=
  fun ι j => from_formula (D.equal M j (ι i))

theorem TermWith.shift (a : TermWith M a') (σ : Nat → Nat) :
    TermWith M (fun s => a' (fun i => s (σ i))) :=
  fun ι j => a (fun i => ι (σ i)) j

theorem TermWith.bind (a : TermWith M a') (Q : (Nat → M.obj) → M.obj → Prop)
    (test : CodeWith M (fun s => Q (fun i => s (i+1)) (s 0))) :
    CodeWith M (fun s => Q s (a' s)) := by
  have expr : CodeWith M (fun s => ∃ x, x = a' s ∧ Q s x) :=
    CodeWith.some (P := fun s x => x = a' s ∧ Q s x) ((a Nat.succ 0).both test)
  exact expr.congr fun s => ⟨by rintro ⟨_,rfl,h⟩;exact h,fun h => ⟨_,rfl,h⟩⟩

theorem TermWith.binary (a : TermWith M a') (b : TermWith M b')
    (op : M.obj → M.obj → M.obj)
    (test : ∀ i j k : Nat, M.D (fun s => s i = op (s j) (s k))) :
    TermWith M (fun s => op (a' s) (b' s)) := by
  intro ι i
  apply (a.shift ι).bind (fun s x => s i = op x (b' (fun j => s (ι j))))
  exact (b.shift (fun j => ι j + 1)).bind (fun s y => s (i+1) = op (s 0) y) (from_formula (test (i+2) 1 0))

theorem TermWith.unary (a : TermWith M a') (op : M.obj → M.obj)
    (test : ∀ i j : Nat, M.D (fun s => s i = op (s j))) :
    TermWith M (fun s => op (a' s)) := by
  intro ι i
  exact (a.shift ι).bind (fun s x => s i = op x) (from_formula (test (i+1) 0))

theorem TermWith.relation (a : TermWith M a') (b : TermWith M b')
    (rel : M.obj → M.obj → Prop)
    (test : ∀ i j : Nat, M.D (fun s => rel (s i) (s j))) :
    CodeWith M (fun s => rel (a' s) (b' s)) := by
  apply a.bind (fun s x => rel x (b' s))
  exact (b.shift Nat.succ).bind (fun s y => rel (s 0) y) (from_formula (test 1 0))

theorem TermWith.eq (a : TermWith M a') (b : TermWith M b') :
    CodeWith M (fun s => a' s = b' s) := a.relation b Eq (D.equal M)

theorem TermWith.mem (a : TermWith M a') (b : TermWith M b') :
    CodeWith M (fun s => M.mem (a' s) (b' s)) := a.relation b M.mem (D.atom M)
theorem param_fixed (M : ZFCModel.{0}) (x : M.obj) : TermWith M (fun _ => x) :=
  fun _ j => ⟨.eq 0 1,push (.inl j) (fun _ => .inr x),fun _ => Iff.rfl⟩

theorem TermWith.pair (a : TermWith M a') (b : TermWith M b') :
    TermWith M (fun s => M.pair (a' s) (b' s)) := a.binary b M.pair (D.pairEq M)

theorem TermWith.ordered (a : TermWith M a') (b : TermWith M b') :
    TermWith M (fun s => M.ordered (a' s) (b' s)) := (a.pair a).pair (a.pair b)

theorem TermWith.succ (a : TermWith M a') :
    TermWith M (fun s => M.succ (a' s)) := a.unary M.succ (D.succEq M)

theorem TermWith.power (a : TermWith M a') :
    TermWith M (fun s => M.power (a' s)) :=
  a.unary M.power (fun i j => (term_var M j).power id i)

theorem TermWith.union (a : TermWith M a') :
    TermWith M (fun s => M.sUnion (a' s)) :=
  a.unary M.sUnion (fun i j => (term_var M j).union id i)

theorem TermWith.app (ok : DefaultEmpty M) (a : TermWith M a') (b : TermWith M b') :
    TermWith M (fun s => M.app (a' s) (b' s)) :=
  a.binary b M.app (fun i j k => TermAt.app ok (term_var M j) (term_var M k) id i)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

