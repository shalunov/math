import RelayLineCanonical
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

def stride (V : ZFCModel.{0}) (o e k a : V.obj) :=
  FunctionOn V a o o ∧ V.atPair a e k ∧
    ∀ i j n, V.atPair a i j → n = V.succ i → ∃ u, V.atPair a n u ∧ u = V.succ j

theorem dStride (V : ZFCModel.{0}) (o e k a : Nat) :
    V.D (fun s => stride V (s o) (s e) (s k) (s a)) := by
  unfold stride FunctionOn
  repeat first | apply D.succEq | apply D.atPair | apply D.atom | apply D.orderedEq |
    apply D.some | apply D.every | apply D.both | apply D.imp | apply D.equal

theorem stride.map (h : stride V V.omega V.empty k a) : V.Map a V.omega V.omega :=
  function_on.mp h.1

theorem stride.start (h : stride V V.omega V.empty k a) : V.app a V.empty = k :=
  map_at h.map h.2.1

theorem stride.step (h : stride V V.omega V.empty k a) (m : V.mem n V.omega) :
    V.app a (V.succ n) = V.succ (V.app a n) := by
  obtain ⟨_,p,rfl⟩ := h.2.2 _ _ _ (h.map.2 _ m).2 rfl
  exact map_at h.map p

theorem stride.exists (m : V.mem k V.omega) : ∃ a, stride V V.omega V.empty k a := by
  obtain ⟨_,r⟩ := V.relate V.omega V.omega (V.env V.omega)
    (fun s => s 1 = V.succ (s 0)) (by apply ZFCModel.D.succEq)
  change V.Rel V.omega V.omega _ (fun i j => j = V.succ i) at r
  obtain ⟨f,j,t⟩ := select r (fun _ u => ⟨_,V.laws.infinity.1.2 _ u,rfl⟩)
  obtain ⟨a,b,c⟩ := V.iterate j m
  refine ⟨a,function_on.mpr b,c.1,?_⟩
  rintro i l _ w rfl
  have q := (pair_domain b w).1
  exact ⟨_,(b.2 _ (V.laws.infinity.1.2 _ q)).2,by
    rw [V.run_eval j b c _ q,t _ (b.2 _ q).1,map_at b w]⟩

theorem stride.same (p : stride V V.omega V.empty k a) (q : stride V V.omega V.empty k b) :
    ∀ i, V.mem i V.omega → V.app a i = V.app b i := by
  have d : ∀ i, V.mem i V.omega → ∃ j, V.atPair a i j ∧ V.atPair b i j := by
    refine V.induct (push a (V.env b)) (fun z => ∃ j, V.atPair (z 1) (z 0) j ∧ V.atPair (z 2) (z 0) j)
      (by int16410) ⟨_,p.2.1,q.2.1⟩ ?_
    rintro i _ ⟨j,h,r⟩
    obtain ⟨_,e,rfl⟩ := p.2.2 _ _ _ h rfl
    obtain ⟨_,u,rfl⟩ := q.2.2 _ _ _ r rfl
    exact ⟨_,e,u⟩
  intro i m
  obtain ⟨_,h,r⟩ := d _ m
  exact (map_at p.map h).trans (map_at q.map r).symm

end IU13B2.Dyadic.InternalTree.Loom
