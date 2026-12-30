import RelayLineEnds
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

theorem localOpen.outsideWord (x : V.obj) (m : V.mem k V.omega) :
    localOpen V (fun z => ¬MatchesWord V x z k) :=
  fun _ _ e => ⟨_,m,fun _ _ w t => e (bits_trans t (bits_symm w))⟩

theorem lineModel.neighborhood (h : lineModel V X b Y) (a : V.mem x (C V)) (c : V.mem y (C V))
    (i : V.mem (V.app b x) Y) (n : V.app b x ≠ V.app b y) :
    ∃ A k, lineOpen V Y b A ∧ V.mem k V.omega ∧
      (∀ u, V.mem u (C V) → MatchesWord V x u k → V.mem (V.app b u) A) ∧
      ∀ v, V.mem v (C V) → MatchesWord V y v k → ¬V.mem (V.app b v) A := by
  obtain ⟨k,d,p⟩ := h.1.small (h.sub _ i) c n.symm
  obtain ⟨A,t⟩ := V.cut Y (push (C V) (push b (push y (V.env k))))
    (fun s => ∀ z, V.mem z (s 1) → V.atPair (s 2) z (s 0) →
      ¬MatchesWord V (s 3) z (s 4)) (by unfold MatchesWord; int16410)
  have o : ∀ u, V.mem u A ↔ V.mem u Y ∧ ∀ z, V.mem z (C V) → V.app b z = u →
      ¬MatchesWord V y z k := by
    intro u
    rw [t]
    exact and_congr_right fun _ => ⟨fun r z m e => r z m (e ▸ (h.1.map.2 _ m).2),
      fun r z m e => r z m (map_at h.1.map e)⟩
  have q := h.open_if (localOpen.outsideWord y d) o
  obtain ⟨j,e,r⟩ := q.2 _ a ((o _).mpr ⟨i,p⟩)
  obtain ⟨w,m,l,s⟩ := InternalTree.larger d e
  exact ⟨A,w,q,m,fun _ f v => r _ f (InternalTree.shrink v s),
    fun _ f v g => ((o _).mp g).2 _ f rfl (InternalTree.shrink v l)⟩

theorem line_rectangle (h : V.Product Y Y H) (g : V.Product A B U) (p : lineOpen V Y b A)
    (q : lineOpen V Y b B) : linePlaneOpen V H b U := by
  constructor
  · intro z m
    obtain ⟨x,y,i,j,rfl⟩ := (g z).mp m
    exact (h _).mpr ⟨_,_,p.1 _ i,q.1 _ j,rfl⟩
  intro x y a c d
  obtain ⟨i,j⟩ := (product_entry g _ _).mp d
  obtain ⟨k,e,r⟩ := p.2 _ a i
  obtain ⟨n,s,t⟩ := q.2 _ c j
  obtain ⟨w,m,l,v⟩ := InternalTree.larger e s
  exact ⟨w,m,fun _ _ f f' u u' => (product_entry g _ _).mpr
    ⟨r _ f (InternalTree.shrink u l),t _ f' (InternalTree.shrink u' v)⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
