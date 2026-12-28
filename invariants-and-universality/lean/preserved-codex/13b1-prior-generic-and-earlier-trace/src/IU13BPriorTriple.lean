import IU13BPriorReal

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


variable (e : Frame V T A f F I)
include e

theorem Frame.pair (l : Recovers V T A f F I x) (r : Recovers V T A f F I y) :
    Recovers V T A f F I (V.pair x y) := by
  apply e.step (Cross.pair_count V _ _)
  intro i h
  rcases (V.laws.pair_spec _ _ _).mp h with rfl|rfl
  · exact l
  exact r

theorem Frame.ordered (l : Recovers V T A f F I x) (r : Recovers V T A f F I y) :
    Recovers V T A f F I (V.ordered x y) := e.pair (e.pair l l) (e.pair l r)

theorem Frame.tag (t' : V.mem x B'₀.tags) : Recovers V T A f F I x := by
  obtain ⟨i,k,u,v,hi,hk,hu,hv,rfl⟩ := (B'₀.table _).mp t'
  exact e.ordered (e.digit hi) (e.ordered (e.digit hk) (e.ordered (e.real hu) (e.real hv)))

theorem Frame.triple (t' : Triple B'₀ x) : Recovers V T A f F I x := by
  obtain ⟨p,q,hp,hq,_,rfl⟩ := t'
  apply e.ordered
  · obtain ⟨X,c,b,w⟩ := asMap hp
    apply e.step (Fragment.count_map w c)
    intro z hz
    obtain ⟨i,hi,rfl⟩ := w.1 _ hz
    exact e.ordered (e.real (b _ hi)) (e.real (w.2 _ hi).1)
  obtain ⟨s,J,b,rfl⟩ := split_stock B'₀ hq
  obtain ⟨u,c⟩ := (B'₀.stemsets _).mp b.1
  obtain ⟨v,c'⟩ := (B'₀.handsets _).mp b.2.1
  exact e.ordered (e.step (Cross.finite_count c) (fun _ l => e.tag (B'₀ := B'₀) (u _ l)))
    (e.step (Cross.finite_count c') (fun _ l => e.real (v _ l)))

end IU13B1.Prior
