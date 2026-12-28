import RiseNumbering
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}


def CodesAll (M : Presentation O) (N U F : V.obj) :=
  ∀ {G} (g : Generic O G), ∀ t, t ∈ G → V.mem t U →
    Numbering (extension M g) (g.name (V.app F t)) (g.name N) (extension M g).omega

theorem switchboard [Countable V.obj] (M : Presentation O)
    (b₀ : V.mem b M.carrier) (i : Describes Condition φ₀)
    (d : Pool V φ₀ M.carrier M.edges V.omega V.empty H N) :
    ∃ U F B, Screen V M.carrier M.edges b U ∧ V.Map F U B ∧ CodesAll M N U F := by
  obtain ⟨φ,w⟩ := numbering_code
  obtain ⟨o,z⟩ := labels_total V M.carrier V.omega
  obtain ⟨_,B,y,_,_⟩ := mix M φ N o
  obtain ⟨_,s⟩ := V.relate M.carrier B (push M.edges (push N (V.env o)))
    (fun a => Interpret V (a 2) (Arg V (a 1) (a 3) (a 4)) φ (a 0)) (by apply dArg)
  change V.Rel M.carrier B _ (fun p f => Interpret V M.edges (Arg V f N o) φ p) at s
  have a := graph_order M
  obtain ⟨U,F,k,m,l⟩ := select_screen a (fun _ h => ((M.valid _).mpr ((M.edge _ _).mp h).1))
    b₀ s (by
      intro p p₀ _
      obtain ⟨G,g,e⟩ := generate O ((M.valid _).mp p₀)
      obtain ⟨A⟩ := stock_exists (extension M g)
      obtain ⟨W,_⟩ := clean_exists A
      have eq := pooled M g d W.carrier (fun _ _ _ m t r =>
        evaluated M g i r m t _ (fun t => (W.valid t).trans (condition A).symm))
      obtain ⟨f,h⟩ := number (triple_size A W)
      obtain ⟨x,rfl⟩ := as_name g f
      have l : φ.holds g.mem (g.name ∘ Arg V x N o) := by
        apply (w (extension M g) (g.name ∘ Arg V x N o)).mpr
        change Numbering (extension M g) (g.name x) (g.name N) (g.name o)
        rw [eq,←check_eq M g z,show IU11121.Extension.check M g V.omega = _ from (checkInclusion M g).natural]
        exact h
      obtain ⟨q,q₀,r⟩ := (g.truth _ _).mp l
      obtain ⟨t,v,j,k'⟩ := g.directed _ e _ q₀
      obtain ⟨a',e',m'⟩ := y t ((M.valid _).mpr j.1)
        ⟨x,(interpret_iff M _ _ j.1).mpr (IU11121.Forcing.monotone _ _ _ r k')⟩
      exact ⟨_,_,(M.valid _).mpr j.1,(M.edge _ _).mpr j,e',m'⟩)
  refine ⟨_,_,_,k,m,?_⟩
  intro G g t gt tu
  have t₀ := (w (extension M g) (g.name ∘ Arg V (V.app F t) N o)).mp
    ((satisfaction M g _ _).mpr ⟨_,gt,l _ tu⟩)
  change Numbering (extension M g) (g.name (V.app F t)) (g.name N) (g.name o) at t₀
  rw [←check_eq M g z,show IU11121.Extension.check M g V.omega = _ from (checkInclusion M g).natural] at t₀
  exact t₀

end IU13B2.Dyadic.InternalTree.Rise
