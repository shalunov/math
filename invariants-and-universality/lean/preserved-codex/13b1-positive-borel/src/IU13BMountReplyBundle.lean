import IU13BMountReplyCarry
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

def box (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : Loom.GStarRound M) (U : M.obj) : M.obj :=
  M.ordered p₀.filter (M.ordered e₁.atoms.high (M.ordered e₁.atoms.cap (M.ordered (M.succ r₁.k) (M.ordered r₁.n (M.ordered r₁.l (M.ordered r₁.k (M.ordered r₁.t (M.ordered r₁.u (M.ordered M.empty (M.ordered r₁.s (M.ordered M.two (M.ordered p₀.book.Ranked (M.ordered p₀.posts (M.ordered p₀.edges (M.ordered p₀.reach (M.ordered p₀.score (M.ordered (NodeCode.offered M h₀ r₁) (M.ordered h₀ (U)))))))))))))))))))

structure Holds (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : Loom.GStarRound M) (X : M.obj) : Prop where
  m1 : M.mem p₀.filter X
  m2 : M.mem e₁.atoms.high X
  m3 : M.mem e₁.atoms.cap X
  m4 : M.mem (M.succ r₁.k) X
  m5 : M.mem r₁.n X
  m6 : M.mem r₁.l X
  m7 : M.mem r₁.k X
  m8 : M.mem r₁.t X
  m9 : M.mem r₁.u X
  m10 : M.mem M.empty X
  m11 : M.mem r₁.s X
  m12 : M.mem M.two X
  m13 : M.mem p₀.book.Ranked X
  m14 : M.mem p₀.posts X
  m15 : M.mem p₀.edges X
  m16 : M.mem p₀.reach X
  m17 : M.mem p₀.score X
  m18 : M.mem (NodeCode.offered M h₀ r₁) X
  m19 : M.mem h₀ X

theorem unbox (tx : M.isTrans X) (bx : M.mem (box p₀ h₀ r₁ U) X) :
    Holds p₀ h₀ r₁ X ∧ M.mem U X := by
  unfold box at bx
  obtain ⟨m1,bx⟩ := ordered_parts tx bx
  obtain ⟨m2,bx⟩ := ordered_parts tx bx
  obtain ⟨m3,bx⟩ := ordered_parts tx bx
  obtain ⟨m4,bx⟩ := ordered_parts tx bx
  obtain ⟨m5,bx⟩ := ordered_parts tx bx
  obtain ⟨m6,bx⟩ := ordered_parts tx bx
  obtain ⟨m7,bx⟩ := ordered_parts tx bx
  obtain ⟨m8,bx⟩ := ordered_parts tx bx
  obtain ⟨m9,bx⟩ := ordered_parts tx bx
  obtain ⟨m10,bx⟩ := ordered_parts tx bx
  obtain ⟨m11,bx⟩ := ordered_parts tx bx
  obtain ⟨m12,bx⟩ := ordered_parts tx bx
  obtain ⟨m13,bx⟩ := ordered_parts tx bx
  obtain ⟨m14,bx⟩ := ordered_parts tx bx
  obtain ⟨m15,bx⟩ := ordered_parts tx bx
  obtain ⟨m16,bx⟩ := ordered_parts tx bx
  obtain ⟨m17,bx⟩ := ordered_parts tx bx
  obtain ⟨m18,bx⟩ := ordered_parts tx bx
  obtain ⟨m19,bx⟩ := ordered_parts tx bx
  exact ⟨⟨m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15,m16,m17,m18,m19⟩,bx⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
