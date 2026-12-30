import RelayLinePlot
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

def mixedAt (V : ZFCModel.{0}) (o e k x : V.obj) :=
  ¬ MatchesWord V e x k ∧ ¬ MatchesWord V o x k

def inLineBand (V : ZFCModel.{0}) (o e c b Y k u : V.obj) :=
  V.mem u Y ∧ ∀ z, V.mem z c → V.atPair b z u → mixedAt V o e k z

def isBand (V : ZFCModel.{0}) (b Y k A : V.obj) :=
  ∀ u, V.mem u A ↔ inLineBand V V.omega V.empty (C V) b Y k u

theorem isBand.exists (V : ZFCModel.{0}) (b Y k : V.obj) : ∃ A, isBand V b Y k A := by
  obtain ⟨A,t⟩ := V.cut Y (push V.omega (push V.empty (push (C V) (push b (V.env k)))))
    (fun s => ∀ z, V.mem z (s 3) → V.atPair (s 4) z (s 0) →
      mixedAt V (s 1) (s 2) (s 5) z) (by unfold mixedAt MatchesWord; int16410)
  exact ⟨A,t⟩

theorem isBand.isOpen (h : lineModel V X b Y) (w : isBand V b Y k A) (m : V.mem k V.omega) :
    lineOpen V Y b A := by
  apply h.open_if ((localOpen.outsideWord V.empty m).inter (localOpen.outsideWord V.omega m))
  intro u
  rw [w,inLineBand]
  exact and_congr_right fun _ => ⟨fun p z i t => p z i (t ▸ (h.1.map.2 _ i).2),
    fun p z i t => p z i (map_at h.1.map t)⟩

theorem lineModel.cover (h : lineModel V X b Y) (m : V.mem x Y) :
    ∃ k, V.mem k V.omega ∧ ∀ j, V.sub k j → inLineBand V V.omega V.empty (C V) b Y j x := by
  obtain ⟨u,l,r⟩ := (h.2 _).mp m
  obtain ⟨i,d,p⟩ := h.1.small u (lineEmpty V) (by rw [h.1.leftEnd]; exact Ne.symm l)
  obtain ⟨j,e,q⟩ := h.1.small u (lineFull V) (by rw [h.1.rightEnd]; exact Ne.symm r)
  obtain ⟨k,a,f,g⟩ := InternalTree.larger d e
  refine ⟨k,a,fun _ t => ⟨m,?_⟩⟩
  intro z c v
  have y := map_at h.1.map v
  exact ⟨fun w => p _ c y (InternalTree.shrink (InternalTree.shrink w t) f),
    fun w => q _ c y (InternalTree.shrink (InternalTree.shrink w t) g)⟩

theorem isBand.mixed (h : lineModel V X b Y) (w : isBand V b Y k A)
    (m : V.mem x (C V)) (q : V.mem (V.app b x) A) : mixedAt V V.omega V.empty k x :=
  ((w _).mp q).2 _ m (h.1.map.2 _ m).2

theorem mixedAt.positive (t : mixedAt V V.omega V.empty k x) : ∃ j, V.mem j k := by
  by_contra a
  exact t.1 fun _ b => (a ⟨_,b⟩).elim

end IU13B2.Dyadic.InternalTree.Loom
