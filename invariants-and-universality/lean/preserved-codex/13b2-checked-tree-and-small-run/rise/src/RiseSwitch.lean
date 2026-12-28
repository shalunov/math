import RiseStitch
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

def Switch (V : ZFCModel.{0}) (E N R b U F : V.obj) :=
  ∃ w, V.atPair N w b ∧ ∀ t u, V.mem t U → V.atPair F t u →
    SyntaxAll.test V E R t w u ∧ SyntaxAll.test V E R t u w

def PatchReady (V : ZFCModel.{0}) (P E N b U B F : V.obj) :=
  V.mem b P ∧ (∃ v, Belongs V E b v N) ∧ Screen V P E b U ∧ V.Map F U B ∧
  ∀ t u, V.mem t U → V.atPair F t u → Belongs V E t u N

def PatchLaw (V : ZFCModel.{0}) (φ ψ : Formula) (o z : V.obj) :=
  ∀ P E, Presented V P E → ∀ a H N Y R, V.Ordinal a → RankStage V a H →
    Pool V φ P E o z H N → Pool V ψ P E o z Y R →
    ∀ b U B F, PatchReady V P E N b U B F → Switch V E N R b U F

theorem try_switch [Countable V.obj] (d : Describes Condition φ₀)
    (e : Describes SyntaxAll.Graph ψ₀) : PatchLaw V φ₀ ψ₀ V.omega V.empty := by
  intro P E r a H N Y R ord st m l b U B F j
  obtain ⟨O,M,rfl,rfl⟩ := SyntaxAll.realize r
  obtain ⟨b₀,⟨v,s⟩,c,f,i⟩ := j
  have ok (t) (n : V.mem t U) := i t _ n (f.2 _ n).2
  obtain ⟨w,u,g⟩ := uniform_child M d ord st m s ((M.valid _).mp b₀) c f ok
  refine ⟨w,u,?_⟩
  intro t x n k
  have t₀ := ((M.edge _ _).mp (c.1 _ n)).1
  have claim (y z) (q : ∀ {G} (h : Generic O G), t ∈ G →
      h.name y = h.name x ∧ h.name z = h.name x) : SyntaxAll.test V M.edges R t y z := by
    apply (interpret_iff M _ _ t₀).mpr
    apply forced_not _ _ t₀
    intro G h ht
    obtain ⟨A⟩ := stock_exists (extension M h)
    obtain ⟨W,p,r₀⟩ := pair_pool M M h d e m l A
    have hv : h.mem (h.name x) (h.name N) :=
      (satisfaction M h (.mem 0 1) (push x (V.env N))).mpr ⟨_,ht,i t x n k⟩
    rw [p] at hv
    apply (holds_entry (extension M h).toSets (h.name ∘ Arg V R y z)
      (extension M h).laws 0 1 2).mpr
    change (extension M h).atPair (h.name R) (h.name y) (h.name z)
    rw [r₀,(q h ht).1,(q h ht).2]
    exact (W.edge _ _).mpr (self ((W.valid _).mp hv))
  have eq {G} (h : Generic O G) (e : t ∈ G) : h.name w = h.name x :=
    (g t n h e).trans (congrArg h.name (map_at f k))
  exact ⟨claim _ _ (fun h m => ⟨eq h m,rfl⟩),claim _ _ (fun h m => ⟨rfl,eq h m⟩)⟩

end IU13B2.Dyadic.InternalTree.Rise
