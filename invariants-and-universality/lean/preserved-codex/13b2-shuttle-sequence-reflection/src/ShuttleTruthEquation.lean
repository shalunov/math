import ShuttleCellTruth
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

variable {K₀ J₀ : V.obj} {t' Y' : E.obj}
variable (b' : NetworkPins V U A f i Z X R K₀ J₀)

theorem lit_logic (w : Circuit V A L R f) (a : V.mem i A) (K t : V.obj) :
    Lit V A L K t i ↔ (¬∃ n, V.mem n t ∧ V.atPair K i n) ∧
      ¬ ∃ j, V.mem j A ∧ V.atPair L i j ∧ Lit V A L K t j := by
  obtain ⟨F,q,l⟩ := solved w K t
  refine ((and_iff_right a).symm.trans ((l _).symm.trans (q.2 _ a))).trans ?_
  exact and_congr Iff.rfl (not_congr (exists_congr fun j => and_congr_right fun b =>
    and_congr_right fun _ => (l _).trans (and_iff_right b)))

theorem inherited_logic (e : Inclusion V E) (w : Circuit V A L R f) (a : V.mem i A)
    (K : V.obj) (r : E.mem t' (C E)) :
    Lit E (e.j A) (e.j L) (e.j K) t' (e.j i) ↔
      (¬∃ n, V.mem n V.omega ∧ V.atPair K i n ∧ E.mem (e.j n) t') ∧
      ¬ ∃ j, V.mem j A ∧ V.atPair L i j ∧ Lit E (e.j A) (e.j L) (e.j K) t' (e.j j) := by
  rw [lit_logic (w.up e) ((e.mem _ _).mpr a)]
  apply and_congr <;> apply not_congr
  · constructor
    · rintro ⟨n,k,l⟩
      have d := (E.laws.power_spec _ _).mp r _ k
      rw [←e.natural] at d
      obtain ⟨j,h,rfl⟩ := (e.members _ _).mp d
      exact ⟨_,h,(e.graph _ _ _).mp l,k⟩
    exact fun ⟨_,_,l,k⟩ => ⟨_,k,(e.graph _ _ _).mpr l⟩
  constructor
  · rintro ⟨j,l,h,v⟩
    obtain ⟨_,b,rfl⟩ := (e.members _ _).mp l
    exact ⟨_,b,(e.graph _ _ _).mp h,v⟩
  exact fun ⟨_,b,h,v⟩ => ⟨_,(e.mem _ _).mpr b,(e.graph _ _ _).mpr h,v⟩

end IU13B2.Dyadic.InternalTree.Loom
