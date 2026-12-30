import B2LevyAssembly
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

def gamesFor (V : ZFCModel.{0}) {δ : V.obj} (a : actualAlphabet V δ)
    (tasks : Set (copyRequest V)) (R N : V.obj) :=
  levyAssemblies V a.gen a.H a.F tasks R ∧ levyAssemblies V a.gen a.H a.F tasks N

theorem gamesFor.winners {tasks : Set (copyRequest V)} {a : actualAlphabet V δ}
    (h : gamesFor V a tasks R N) (b : branchAnswers V tasks) :
    won V R ∧ won V N :=
  ⟨h.1.win b a.table,h.2.win b a.table⟩

def originalGames (V : ZFCModel.{0}) {δ : V.obj} (a : actualAlphabet V δ)
    (tasks : Set (copyRequest V)) :=
  ∀ (I : V.obj → Prop) Q H π X f k R N, Grid V π → vertical V X → closedTests V X →
    mountedSigns V X → jointPlayers V I Q H π X f k R N →
    signedPayoff V R → signedPayoff V N → bothProjections V R → bothProjections V N →
    gamesFor V a tasks R N

theorem originalGames.winners {tasks : Set (copyRequest V)} {a : actualAlphabet V δ}
    {I : V.obj → Prop} (w : originalGames V a tasks) (b : branchAnswers V tasks)
    (s : Grid V π) (v : vertical V X) (t : closedTests V X) (m : mountedSigns V X)
    (j : jointPlayers V I Q H π X f k R N) : won V R ∧ won V N := by
  obtain ⟨r,n⟩ := j.signedPayoffs s m
  exact (w _ _ _ _ _ _ _ _ _ s v t m j r n r.onRegisters n.onRegisters).winners b

variable {δ' : (extension M g).obj} {a' : actualAlphabet (extension M g) δ'}
variable {tasks : Set (copyRequest (extension M g))}

theorem originalGames.prepared (w : originalGames (extension M g) a' tasks)
    (b : branchAnswers (extension M g) tasks) : finalDecisions M g := by
  intro X _ v t m π s f k R N p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,j⟩ := p
  exact w.winners b s v t m j.1

theorem originalGames.direct (w : originalGames (extension M g) a' tasks)
    (b : branchAnswers (extension M g) tasks) : twoDecisions M g := by
  intro X _ v t m π s f k R N p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,j⟩ := p
  exact w.winners b s v t m j.1


end IU13B2.Dyadic.InternalTree.Loom
