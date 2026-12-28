import RelayLevelNames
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

def finalOrLess (V : ZFCModel.{0}) (i : V.obj) := V.mem i V.omegaTwo ∨ i = V.omegaTwo

theorem finalOrLess.sub (h : finalOrLess V i) : V.sub i V.omegaTwo :=
  h.elim (fun m => V.laws.omegaTwo_spec.1.1.1 _ m) fun t => t ▸ fun _ => id

theorem finalOrLess.ord (h : finalOrLess V i) : V.Ordinal i :=
  h.elim (ord_mem V.laws.omegaTwo_spec.1.1) fun t => t ▸ V.laws.omegaTwo_spec.1.1

theorem cut_full_order (it : Iteration V P L T D₀) : Cut V P V.omegaTwo P := by
  intro p
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  obtain ⟨_,_,u,k⟩ := it.supports _ h
  exact fun _ m => u _ ((k _).mp m)

theorem extend_level [Countable V.obj] (it : Iteration V P L T D₀)
    (h : finalOrLess V i) (c : Cut V P i X)
    (g : Generic (internalOrder (cut_order it.orderOn c)) G) :
    ∃ I, Generic (internalOrder it.orderOn) I ∧ segment V I X = G := by
  rcases h with m|rfl
  · exact extend_cut it m c g
  obtain rfl := Rise.cut_unique (cut_full_order it) c
  have w : Generic (internalOrder it.orderOn) G := g
  exact ⟨G,w,Set.ext fun _ => ⟨fun r => r.1,fun r => ⟨r,w.valid _ r⟩⟩⟩

theorem cut_under (c : Cut V P i X) (d : Cut V P x Q) (l : V.sub x i) : Cut V X x Q := by
  intro p
  refine (d p).trans ?_
  exact ⟨fun m => ⟨(c _).mpr ⟨m.1,fun _ n => l _ (m.2 _ n)⟩,m.2⟩,
    fun m => ⟨((c _).mp m.1).1,m.2⟩⟩

theorem segment_under (c : Cut V P i X) (d : Cut V P x Q) (l : V.sub x i) (G : Set V.obj) :
    segment V (segment V G X) Q = segment V G Q :=
  Set.ext fun _ => ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,((cut_under c d l _).mp m.2).1⟩,m.2⟩⟩

theorem level_part [Countable V.obj] (it : Iteration V P L T D₀)
    (h : finalOrLess V i) (c : Cut V P i X) (d : Cut V P x Q) (l : V.mem x i)
    (g : Generic (internalOrder (cut_order it.orderOn c)) G) :
    Generic (internalOrder (cut_order it.orderOn d)) (segment V G Q) ∧ keepsSlots V G Q x := by
  obtain ⟨I,t,rfl⟩ := extend_level it h c g
  have x₀ := h.sub _ l
  have e := segment_under c d (h.ord.1 _ l) I
  constructor
  · rw [e]; exact segment_generic it x₀ d t
  intro y p v m j k
  rw [e]
  exact keeps_cut it t x₀ d _ _ _ m j.1 k

end IU13B2.Dyadic.InternalTree.Loom
