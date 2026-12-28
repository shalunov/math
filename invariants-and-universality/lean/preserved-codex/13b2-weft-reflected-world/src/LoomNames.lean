import LoomPack
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


def CarrierName (M : Presentation O) (N : V.obj) :=
  ∀ {G} (g : Generic O G) (A : Stock (extension M g)), ∃ W : Presentation (tripleOrder A),
    g.name N = W.carrier

def Libraries (M : Presentation O) (π k N U F : V.obj) :=
  ∀ {G} (g : Generic O G), ∀ t, t ∈ G → V.mem t U →
    let E := extension M g
    let e := checkInclusion M g
    LibraryOf E E.omega (C E) E.empty E.one (e.j π) (e.j k) (g.name N) (g.name (V.app F t))

theorem libraries [Countable V.obj] (M : Presentation O) (b₀ : V.mem b M.carrier)
    (p : Grid V π) (k : V.obj) (d : CarrierName M N) :
    ∃ U F B, Screen V M.carrier M.edges b U ∧ V.Map F U B ∧ Libraries M π k N U F := by
  obtain ⟨φ,w⟩ := printed_code
  obtain ⟨o,z⟩ := labels_total V M.carrier (key V π k)
  have address_eq {G : Set V.obj} (g : Generic O G) :
      g.name o = key (extension M g) ((checkInclusion M g).j π) ((checkInclusion M g).j k) :=
    (check_eq M g z).symm.trans (key_up (checkInclusion M g) _ _)
  obtain ⟨_,B,y,_,_⟩ := mix M φ N o
  obtain ⟨_,s⟩ := V.relate M.carrier B (push M.edges (push N (V.env o)))
    (fun a => Interpret V (a 2) (Arg V (a 1) (a 3) (a 4)) φ (a 0)) (by apply dArg)
  change V.Rel M.carrier B _ (fun p f => Interpret V M.edges (Arg V f N o) φ p) at s
  obtain ⟨U,F,v,m,l⟩ := select_screen (graph_order M)
    (fun _ h => ((M.valid _).mpr ((M.edge _ _).mp h).1)) b₀ s (by
      intro q q₀ _
      obtain ⟨G,g,e⟩ := generate O ((M.valid _).mp q₀)
      obtain ⟨A⟩ := stock_exists (extension M g)
      obtain ⟨W,r⟩ := d g A
      obtain ⟨f,h⟩ := dictionary W (grid_up p (checkInclusion M g)) ((checkInclusion M g).j k)
      obtain ⟨x,rfl⟩ := as_name g f
      have a : φ.holds g.mem (g.name ∘ Arg V x N o) := by
        apply (w (extension M g) (g.name ∘ Arg V x N o)).mpr
        change Printed (extension M g) (g.name x) (g.name N) (g.name o)
        rw [r,address_eq g]
        exact printed_iff.mpr h
      obtain ⟨p,p₀,r₀⟩ := (g.truth _ _).mp a
      obtain ⟨t,_,j,k'⟩ := g.directed _ e _ p₀
      obtain ⟨a',e',m'⟩ := y t ((M.valid _).mpr j.1)
        ⟨x,(interpret_iff M _ _ j.1).mpr (IU11121.Forcing.monotone _ _ _ r₀ k')⟩
      exact ⟨_,_,(M.valid _).mpr j.1,(M.edge _ _).mpr j,e',m'⟩)
  refine ⟨_,_,_,v,m,?_⟩
  intro G g t gt tu E e
  have a := (w (extension M g) (g.name ∘ Arg V (V.app F t) N o)).mp
    ((satisfaction M g _ _).mpr ⟨_,gt,l _ tu⟩)
  change Printed (extension M g) (g.name (V.app F t)) (g.name N) (g.name o) at a
  rw [address_eq g] at a
  exact printed_iff.mp a

end IU13B2.Dyadic.InternalTree.Loom
