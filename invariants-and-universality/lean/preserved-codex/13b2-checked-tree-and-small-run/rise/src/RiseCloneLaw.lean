import RiseCopies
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

def CloneLaw (V : ZFCModel.{0}) (φ ψ : Formula) (o z : V.obj) :=
  ∀ P E, Presented V P E → ∀ a H N Y R, V.Ordinal a → RankStage V a H →
    Pool V φ P E o z H N → Pool V ψ P E o z Y R → Copies V z P E N R

theorem cloneF (φ ψ : Formula) : Uniform (fun M s => CloneLaw M φ ψ (s 0) (s 1)) := by
  unfold CloneLaw Copies Decor Kid Presented Sets.Ordinal Sets.isTrans SyntaxAll.test
  repeat first | apply stageSizeF | apply poolF | apply argF | apply belongsF
               | apply SyntaxAll.entryF | apply memF | apply eqF | apply subF | apply toF
               | apply con | apply dis | apply allF | apply exF | apply pairF | apply SyntaxAll.cond

theorem clone_law (V : ZFCModel.{0}) (i : Describes Condition φ₀)
    (j : Describes SyntaxAll.Graph ψ₀) : CloneLaw V φ₀ ψ₀ V.omega V.empty := by
  let H : ZFCModel.{0} := ⟨IU11121.Hull.small V.toSets,IU11121.Hull.laws V.toSets V.laws⟩
  have c : Countable H.obj := Set.countable_range (fun i => IU11121.Hull.run V.toSets i 0)
  obtain ⟨φ,h⟩ := cloneF φ₀ ψ₀
  let s := push H.omega (H.env H.empty)
  apply (h V (fun i => (s i).val)).mp
  apply (IU11121.Hull.holds V.toSets φ s).mp
  apply (h H s).mpr
  intro P E r a X N Y R q st m u
  obtain ⟨O,M,rfl,rfl⟩ := SyntaxAll.realize r
  exact clones M i j q st m u

theorem copy_row (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (v₀ : Construction.Row V T a b v)
    (s : ∀ z, V.mem z S → ∃ t, Construction.Row V T a t z)
    (f : ∀ z z', V.mem z S → V.mem z' S → z = z') :
    ∃ w, Decor V V.empty v S w ∧ Construction.Row V T a b w ∧
      Construction.Row V D₀ a b (V.ordered w v) := by
  obtain ⟨Q,E,N,R,_,h,⟨α,H,o,g,l,_⟩,⟨_,_,_,_,j,_⟩,sp⟩ := sys.cells _ ha
  obtain ⟨m,k,r⟩ := (sp.1 _ _).mp v₀
  obtain ⟨w,d,i,t⟩ := clone_law V sys.firstCode sys.secondCode _ _ h _ _ _ _ _ o g l j
    b v S m k r (by
      intro z n
      obtain ⟨x,y⟩ := s z n
      exact ((sp.1 x z).mp y).2.1) f
  obtain ⟨O,M,rfl,rfl⟩ := SyntaxAll.realize h
  have hb := (M.valid _).mp m
  have wk := kid.mpr (child_mem i)
  have bw : Belongs V M.edges b w N := (interpret_iff M (.mem 0 1) (push w (V.env N)) hb).mpr
    ⟨w,⟨_,self hb,i⟩,.same _ _⟩
  exact ⟨_,d,(sp.1 _ _).mpr ⟨m,wk,bw⟩,(spec_test sp).mpr ⟨m,wk,k,t⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
