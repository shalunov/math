import RelayLineInterval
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem lineModel.uniformFiber (h : lineModel V X b Y) (p : V.mem x Y)
    {P : V.obj → V.obj → Prop}
    (o : ∀ u, V.mem u (C V) → V.app b u = x → ∃ k, V.mem k V.omega ∧ P u k)
    (d : ∀ u k j, P u k → V.sub k j → P u j) :
    ∃ k, V.mem k V.omega ∧ ∀ u, V.mem u (C V) → V.app b u = x → P u k := by
  obtain ⟨u,a,e,f⟩ := h.firstCopy p
  obtain ⟨i,m,g⟩ := o _ a e
  obtain ⟨j,n,t⟩ := o _ (h.1.sub _ (h.sub _ p)) (h.fixed p)
  obtain ⟨k,k₀,l,r⟩ := InternalTree.larger m n
  refine ⟨k,k₀,?_⟩
  intro y c q
  rcases h.1.finiteFiber a e f c q with rfl|rfl
  · exact d _ _ _ g l
  exact d _ _ _ t r

theorem lineModel.opens (h : lineModel V X b Y) :
    lineOpen V Y b A ↔ orderLineOpen V Y A := by
  refine ⟨fun a => ⟨a.1,?_⟩,h.ordered_open⟩
  intro x p
  have z := a.1 _ p
  obtain ⟨k,m,v⟩ := h.uniformFiber z
    (P := fun u k => ∀ y, V.mem y (C V) → MatchesWord V u y k → V.mem (V.app b y) A)
    (fun _ c q => a.2 _ c (by change V.mem (V.app b _) A; rw [q]; exact p))
    (fun _ _ _ g t _ d r => g _ d (InternalTree.shrink r t))
  obtain ⟨_,_,i,j,e,f⟩ := h.bracket z m
  refine ⟨_,_,i,j,e,?_⟩
  intro y t o
  obtain ⟨_,g,q,r⟩ := f _ t o
  have w := v _ g q _ (h.1.sub _ (h.sub _ t)) r
  rwa [h.fixed t] at w

theorem lineModel.plane_opens (h : lineModel V X b Y) (u : V.Product Y Y H) :
    linePlaneOpen V H b A ↔ orderPlaneOpen V Y H A := by
  refine ⟨fun a => ⟨a.1,?_⟩,h.plane_open u⟩
  intro x y p
  obtain ⟨r,s⟩ := (product_entry u _ _).mp (a.1 _ p)
  let P (z w k : V.obj) := ∀ i j, V.mem i (C V) → V.mem j (C V) → MatchesWord V z i k →
    MatchesWord V w j k → V.atPair A (V.app b i) (V.app b j)
  have d (z w k j) (m : P z w k) (t : V.sub k j) : P z w j :=
    fun _ _ i i' c c' => m _ _ i i' (InternalTree.shrink c t) (InternalTree.shrink c' t)
  have o (z) (m : V.mem z (C V)) (n : V.app b z = x) :
      ∃ k, V.mem k V.omega ∧ ∀ w, V.mem w (C V) → V.app b w = y → P z w k := by
    apply h.uniformFiber s _ (d z)
    intro w i e
    exact a.2 _ _ m i (by rw [n,e]; exact p)
  obtain ⟨k,m,v⟩ := h.uniformFiber r o (fun _ _ _ g t _ i l => d _ _ _ _ (g _ i l) t)
  obtain ⟨_,_,i,j,e,f⟩ := h.bracket r m
  obtain ⟨_,_,i',j',e',f'⟩ := h.bracket s m
  refine ⟨_,_,_,_,i,j,i',j',e,e',?_⟩
  intro z w t t' q q'
  obtain ⟨_,g,l,n⟩ := f _ t q
  obtain ⟨_,g',l',n'⟩ := f' _ t' q'
  have y₀ := v _ g l _ g' l' _ _ (h.1.sub _ (h.sub _ t)) (h.1.sub _ (h.sub _ t')) n n'
  rwa [h.fixed t,h.fixed t'] at y₀

end IU13B2.Dyadic.InternalTree.Loom
