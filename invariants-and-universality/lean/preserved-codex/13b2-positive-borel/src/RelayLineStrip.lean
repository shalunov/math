import RelayLineRange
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

def strips (V : ZFCModel.{0}) (o a x y : V.obj) :=
  ∀ i j, V.mem i o → V.atPair a i j → (V.mem i y ↔ V.mem j x)

theorem strips.bits (h : strips V V.omega a x y) (e : stride V V.omega V.empty k a)
    (m : V.mem i V.omega) : V.mem i y ↔ V.mem (V.app a i) x := h _ _ m (e.map.2 _ m).2

theorem strips.make (e : stride V V.omega V.empty k a) (x : V.obj) :
    ∃ y, V.mem y (C V) ∧ strips V V.omega a x y := by
  obtain ⟨y,d⟩ := V.cut V.omega (push a (V.env x))
    (fun s => ∃ j, V.atPair (s 1) (s 0) j ∧ V.mem j (s 2)) (by int16410)
  change ∀ i, V.mem i y ↔ V.mem i V.omega ∧ ∃ j, V.atPair a i j ∧ V.mem j x at d
  refine ⟨_,(V.laws.power_spec _ _).mpr (fun _ t => ((d _).mp t).1),?_⟩
  intro i j p q
  rw [d,and_iff_right p]
  exact ⟨fun ⟨_,z,l⟩ => ((map_at e.map z).symm.trans (map_at e.map q)) ▸ l,fun l => ⟨_,q,l⟩⟩

theorem strips.prefix {x' y' : V.obj} (e : stride V V.omega V.empty k a)
    (h : strips V V.omega a x y) (t : strips V V.omega a x' y') (m : V.mem i V.omega)
    (w : MatchesWord V x x' (V.app a i)) : MatchesWord V y y' i := by
  intro j u
  have n := V.omega_ord.1 _ m _ u
  exact (h.bits e n).trans ((w _ ((e.segment m).2.1 _ u)).trans (t.bits e n).symm)

theorem strips.next {x' y' : V.obj} (e : stride V V.omega V.empty k a)
    (h : strips V V.omega a x y) (t : strips V V.omega a x' y') (w : MatchesWord V x x' k)
    (p : bitNext V V.omega x x') : bitNext V V.omega y y' := by
  obtain ⟨j,m,u,z,b,q⟩ := p
  obtain ⟨i,n,rfl⟩ := e.range m (fun l => z ((w _ l).mpr b))
  refine ⟨i,n,h.prefix e t n u,mt (h.bits e n).mp z,(t.bits e n).mpr b,?_⟩
  intro l k₀ r
  have f := q _ (e.map.2 _ k₀).1 ((e.segment k₀).2.1 _ r)
  exact ⟨(h.bits e k₀).mpr f.1,mt (t.bits e k₀).mp f.2⟩

def flatAfter (V : ZFCModel.{0}) (o x k : V.obj) (p : Prop) :=
  ∀ i, V.mem i o → ¬V.mem i k → (V.mem i x ↔ p)

theorem strips.left (e : stride V V.omega V.empty k a) (h : strips V V.omega a x y)
    (m : V.mem y (C V)) (p : flatAfter V V.omega x k False) : y = V.empty := by
  apply same_bits m (digit_is_real V.laws.infinity.1.1)
  exact fun _ i => (h.bits e i).trans ((p _ (e.map.2 _ i).1 (e.ge i)).trans
    (iff_false_intro (V.laws.empty_spec _)).symm)

theorem strips.right (e : stride V V.omega V.empty k a) (h : strips V V.omega a x y)
    (m : V.mem y (C V)) (p : flatAfter V V.omega x k True) : y = V.omega := by
  apply same_bits m ((V.laws.power_spec _ _).mpr (refl _))
  exact fun _ i => (h.bits e i).trans ((p _ (e.map.2 _ i).1 (e.ge i)).trans (iff_true_intro i).symm)

end IU13B2.Dyadic.InternalTree.Loom
