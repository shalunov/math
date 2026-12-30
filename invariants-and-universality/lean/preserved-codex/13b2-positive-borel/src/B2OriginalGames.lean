import B2ForcedFailure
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

/-- If the graph conclusions fail, retain both comparison payoffs on
the very same witness X, with the exact two-stage parameter lift. -/
def lossInRun (M : Presentation O) (g : Generic O S)
    {Ω : IU11121.Forcing.Order (extension M g).toSets} {G : Set (extension M g).obj}
    (N : Presentation Ω) (h : Generic Ω G) (θ : SilverLanguage.Formula (Fin 2)) :=
  let E := extension N h
  ∃ X π f l R U D b w J,
    V.Ordinal b ∧ V.sub D b ∧ silverAt V θ D w ∧ stackedMark M g N h D b J X ∧
    (∀ r, E.mem r X → ∃ x y, E.mem x (C E) ∧ E.mem y (C E) ∧ r = E.ordered x y) ∧
    vertical E X ∧ closedTests E X ∧ ¬planeBorel E X ∧ mountedSigns E X ∧ Grid E π ∧
    finalPair N h X π f l R U ∧ signedPayoff E R ∧ signedPayoff E U ∧
    bothProjections E R ∧ bothProjections E U ∧ (noTable E R ∨ noTable E U)

theorem original_games (M : Presentation O) (g : Generic O S)
    [Countable (extension M g).obj] {P L U D₀ : (extension M g).obj} {φ ψ : Formula}
    (sys : Construction.System (extension M g) P L U D₀ φ ψ) (hc : CH (extension M g))
    (N : Presentation (internalOrder sys.iter.orderOn))
    {G : Set (extension M g).obj} (h : Generic (internalOrder sys.iter.orderOn) G)
    (θ : SilverLanguage.Formula (Fin 2)) (s : silverHolds V (silverEvery θ))
    (t : ¬missingGround V θ) (bad : ¬IU13B.ModelBT.Conclusion (extension N h)) :
    lossInRun M g N h θ := by
  let E := extension N h
  by_contra n
  apply bad
  apply closedBT.printedTests
  intro X a e u
  obtain ⟨D,b,o,m,v⟩ := pull_parameter M g N h X
  obtain ⟨w,z⟩ := (silver_every _ _).mp s D
  by_contra r
  apply t
  refine ⟨D,b,w,o,m,z,?_⟩
  intro J j
  obtain ⟨π,d⟩ := grid_exists E
  have p := closedTests.project sys hc N h u e
  obtain ⟨f,l,R,U₀,q⟩ := (v J j).atPair d p
  obtain ⟨i,k,c,y⟩ := q.projected d p
  apply n
  refine ⟨X,π,f,l,R,U₀,D,b,w,J,o,m,z,v J j,a,e,u,r,p,d,q,i,k,c,y,?_⟩
  by_cases l₀ : won E R
  · right
    apply k.no_table
    intro l₁
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q₀⟩ := q
    exact r (q₀.graph d (dyadic_agreement sys hc N h) a e u ⟨l₀,l₁⟩)
  exact .inl (i.no_table l₀)

end IU13B2.Dyadic.InternalTree.Loom
