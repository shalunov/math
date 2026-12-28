import RelayLabelEntry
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
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem NameSlice.row_value [Countable V.obj] (h : NameSlice M H A₁ U₀ f₀ forms G)
    (v : Visible e G₀ (ownFilter V A₁ f₀ G)) (d : V.Product U₀ U₀ D)
    (k : keepsChecks V H A₁) (m : V.mem M.carrier A₁) (t : V.mem τ A₁)
    (n : namesRows V A f M.carrier N τ) (old : V.Map f A U)
    (z : V.sub U A₁) (fixed : ∀ u, V.mem u U → V.app f₀ u = u) :
    Visible e (localValue e G₀ f₀ τ) (ownFilter V A f (projectedHit V N G)) := by
  obtain ⟨R,l,b⟩ := Read.evaluate (trans_image e h.c.transitive) G₀
  have eq (x) (x₀ : V.mem x A₁) :
      E.app l (collapsed e f₀ x) = localValue e G₀ f₀ x :=
    (interprets _ _ _).choose_spec _ _ _ b ((collapse_cover h.c e).mpr ⟨_,x₀,rfl⟩)
  have j (p) (a : V.mem p A) := z _ (old.2 _ a).1
  intro y
  constructor
  · intro i
    rw [←eq _ t,collapse_rule h.c v h.gen b t] at i
    obtain ⟨u,r,⟨q,s,w⟩,rfl⟩ := i
    obtain ⟨_,p,a,o,c⟩ := n.1 _ _ w
    refine ⟨_,⟨_,a,⟨_,s,o⟩,rfl⟩,?_⟩
    rw [eq _ r,h.checked v k m (j _ a) r c,collapsed,fixed _ (old.2 _ a).1]
  rintro ⟨_,⟨p,a,⟨q,s,w⟩,rfl⟩,rfl⟩
  obtain ⟨u,r,c⟩ := (k _ m).1 _ (j _ a)
  have e₀ := h.checked v k m (j _ a) r c
  rw [collapsed,fixed _ (old.2 _ a).1] at e₀
  obtain ⟨_,l,t'⟩ := h.decides_mem v d r t
  obtain ⟨_,i,b₀,c₀⟩ := h.refine s l
  obtain ⟨_,g,x⟩ := generate O (h.good i)
  obtain ⟨u',r',c'⟩ := n.2 _ _ a (h.gen.inside _ s).2 w
  rw [←e₀]
  apply (t' _ g (g.weaker _ x _ c₀)).mp
  exact (g.members (g.name u) τ).mpr ⟨u',q,g.weaker _ x _ b₀,r',(check_eq _ g c').symm.trans (check_eq _ g c)⟩

end IU13B2.Dyadic.InternalTree.Loom
