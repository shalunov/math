import IU13BMountReplyShift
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

def tables (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : Loom.GStarRound M) (U : M.obj) : M.obj :=
  box p₀ h₀ r₁ (M.ordered p₀.book.Tape (M.ordered p₀.book.Inputs (M.ordered (M.succ r₁.n) (M.ordered p₀.raw (M.ordered p₀.first (M.ordered p₀.book.H (M.ordered p₀.book.Length (U))))))))

structure ActRows (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : Loom.GStarRound M) (X : M.obj) : Prop where
  given : Holds p₀ h₀ r₁ X
  m20 : M.mem p₀.book.Tape X
  m21 : M.mem p₀.book.Inputs X
  m22 : M.mem (M.succ r₁.n) X
  m23 : M.mem p₀.raw X
  m24 : M.mem p₀.first X
  m25 : M.mem p₀.book.H X
  m26 : M.mem p₀.book.Length X

theorem act_rows (tx : M.isTrans X) (bx : M.mem (tables p₀ h₀ r₁ U) X) :
    ActRows p₀ h₀ r₁ X ∧ M.mem U X := by
  obtain ⟨given,bx⟩ := unbox tx bx
  obtain ⟨m20,bx⟩ := ordered_parts tx bx
  obtain ⟨m21,bx⟩ := ordered_parts tx bx
  obtain ⟨m22,bx⟩ := ordered_parts tx bx
  obtain ⟨m23,bx⟩ := ordered_parts tx bx
  obtain ⟨m24,bx⟩ := ordered_parts tx bx
  obtain ⟨m25,bx⟩ := ordered_parts tx bx
  obtain ⟨m26,bx⟩ := ordered_parts tx bx
  exact ⟨⟨given,m20,m21,m22,m23,m24,m25,m26⟩,bx⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
