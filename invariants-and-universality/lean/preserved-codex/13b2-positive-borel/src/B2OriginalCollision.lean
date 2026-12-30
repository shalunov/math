import B2CollisionWin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}

/-- Payoff data from one of the two comparison signs, including the
    other sign and the common underlying test relation. -/
def originalSign (V : ZFCModel.{0}) (R : V.obj) :=
  ∃ I Q H π X f k S N, Grid V π ∧ vertical V X ∧ closedTests V X ∧
    mountedSigns V X ∧ jointPlayers V I Q H π X f k S N ∧
    signedPayoff V S ∧ signedPayoff V N ∧ bothProjections V S ∧
    bothProjections V N ∧ (R = S ∨ R = N)

theorem originalSign.signed (h : originalSign V R) : signedPayoff V R ∧ bothProjections V R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,s,n,t,u,e⟩ := h
  exact e.elim (fun i => i.symm ▸ (And.intro s t)) (fun i => i.symm ▸ (And.intro n u))

theorem original_decisions (h : ∀ R, originalSign (extension M g) R → won (extension M g) R) :
    finalDecisions M g := by
  intro X _ v t m π s f k R N p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,j⟩ := p
  obtain ⟨r,n⟩ := j.1.signedPayoffs s m
  exact ⟨h _ ⟨_,_,_,_,_,_,_,_,_,s,v,t,m,j.1,r,n,r.onRegisters,n.onRegisters,.inl rfl⟩,
    h _ ⟨_,_,_,_,_,_,_,_,_,s,v,t,m,j.1,r,n,r.onRegisters,n.onRegisters,.inr rfl⟩⟩

variable {a' : actualAlphabet V δ} {tasks : Set (copyRequest V)}

def originalArenas (V : ZFCModel.{0}) {δ : V.obj} (a : actualAlphabet V δ)
    (tasks : Set (copyRequest V)) :=
  ∀ R, originalSign V R → ∃ γ T U, playOnTrees V a tasks R γ T U

def originalCollision (V : ZFCModel.{0}) {δ : V.obj} (a : actualAlphabet V δ)
    (tasks : Set (copyRequest V)) :=
  ∃ R γ T U, originalSign V R ∧ noTable V R ∧ playOnTrees V a tasks R γ T U ∧
    collision (checkInclusion (levyPresentation V δ) a.gen) γ T U

theorem originalArenas.alternative (p : originalArenas V a' tasks)
    (b : branchAnswers V tasks) :
    (∀ R, originalSign V R → won V R) ∨ originalCollision V a' tasks := by
  by_cases z : originalCollision V a' tasks
  · exact .inr z
  left
  intro R r
  obtain ⟨_,_,_,t⟩ := p _ r
  by_contra u
  exact z ⟨_,_,_,_,r,r.signed.1.no_table u,t,(t.win_or_collision b).resolve_left u⟩

end IU13B2.Dyadic.InternalTree.Loom
