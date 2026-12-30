import IU13BMountReplyWritten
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
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
variable {r₂ : Loom.GStarRound M} {h' s' y' flag : M.obj}

theorem cell (tr : M.isTrans X) (tm : M.mem T X) (p : M.atPair T a b) :
    M.mem a X ∧ M.mem b X := ordered_parts tr (tr _ tm _ p)

theorem written (tr : M.isTrans X) (tm : M.mem p₀.book.Tape X) (im : M.mem p₀.book.Inputs X)
    (hh : M.mem h₀ p₀.book.H) (raw : Trace p₀ h₀ r₂ x h') :
    Written M X p₀.book.Tape p₀.book.Inputs h₀ h' r₂.n (M.succ r₂.n) M.two
      x r₂.l r₂.k r₂.t r₂.u r₂.w r₂.s := by
  have mount := p₀.scheme.mount
  have ot := (mount.tape.2 _ hh).2
  have nt := (mount.tape.2 _ raw.target).2
  have inp := (mount.inputs.2 _ raw.target).2
  have imap : M.Map (M.app p₀.book.Inputs h') (M.succ r₂.n) e₁.atoms.X := raw.raw.2.1
  rw [e₁.bx] at imap
  have index := (imap.2 _ (at_top _ _)).2
  have read : M.app (M.app p₀.book.Inputs h') r₂.n = x := raw.raw.2.2
  rw [read] at index
  have tape := (mount.decode _ raw.target).1
  rw [raw.length] at tape
  have entered := (tape.2 _ (at_top _ _)).2
  rw [raw.stamp] at entered
  have nm := (cell tr tm nt).2
  exact ⟨_,(cell tr tm ot).2,_,nm,_,(cell tr nm entered).2,_,(cell tr im inp).2,
    ot,nt,raw.sub,entered,rfl,inp,imap,index⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
