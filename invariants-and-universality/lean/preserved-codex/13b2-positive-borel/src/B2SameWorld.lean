import B2Markov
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

def orderKernelConclusion (V : ZFCModel.{0}) :=
  ∀ X b Y H, lineModel V X b Y → V.Product Y Y H → ∀ A, V.sub A H →
    (∀ x, V.mem x Y → orderEvent V Y (V.atPair A x)) →
    orderKernelTests V X Y A → borelOn V H (orderPlaneOpen V Y H) A

theorem orderBT.allKernels (p : orderBT V) : orderKernelConclusion V :=
  fun _ _ _ _ h u _ i v t => p _ _ _ _ h u _ i v (fun _ m => t.trace h m.borel)

structure sameWorldBT (V : ZFCModel.{0}) : Prop where
  cantor : binaryBT V
  line : orderBT V
  kernels : orderKernelConclusion V
  totalMaps : orderTotalConclusion V
  cantorKernels : kernelConclusion V
  cantorTotal : totalConclusion V

theorem closedBT.in_one_model (p : closedBT V) : sameWorldBT V :=
  ⟨p.binary,p.usual_line,p.usual_line.allKernels,p.usual_line.totalMaps,p.binary.kernels,
    fun _ m t => p.binary.total m (fun _ b => t _ (continuous_borel b))⟩

theorem missing_pair [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    (n : ¬sameWorldBT (extension M g)) :
    let E := extension M g
    ∃ A, (∀ t, E.mem t A → ∃ x y, E.mem x (C E) ∧ E.mem y (C E) ∧ t = E.ordered x y) ∧
      vertical E A ∧ closedTests E A ∧ mountedSigns E A ∧
      ∀ (I : E.obj → Prop) Q H π f k R N, Grid E π →
        jointPlayers E I Q H π A f k R N → ¬won E R ∨ ¬won E N := by
  intro E
  by_contra p
  apply n
  apply closedBT.in_one_model
  intro A a e t
  have w := closedTests.project sys hc M g t e
  by_contra no
  refine p ⟨_,a,e,t,w,?_⟩
  intro I Q H π f k R N d j
  by_cases v : won E R
  · exact .inr fun z => no (j.verdict d (dyadic_agreement sys hc M g) t e
      (fun _ i => (j.pairs _).mpr (a _ i)) v z)
  exact .inl v

end IU13B2.Dyadic.InternalTree.Loom
