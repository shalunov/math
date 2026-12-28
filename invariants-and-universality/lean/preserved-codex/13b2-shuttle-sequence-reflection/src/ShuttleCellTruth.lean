import ShuttleBandTruth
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

theorem in_flip (e : Inclusion V E) (A f i : V.obj) (t : E.obj) (n : V.obj) :
    inBand e A f i t (invert V n) ↔ ¬ E.mem (e.j n) t := by
  unfold inBand BandLit invert
  rw [e.ordered]
  constructor
  · rintro (⟨_,h,_⟩|⟨_,h,m⟩|⟨_,_,_,_,_,_,_,_,_,h,_⟩)
    · exact (zero_ne_two V (e.inj _ _ (ordered_inj (M := E) h).1.symm)).elim
    · obtain rfl := (ordered_inj (M := E) h).2
      exact m
    exact (one_ne_two V (e.inj _ _ (ordered_inj (M := E) h).1.symm)).elim
  exact fun h => .inr (.inl ⟨_,rfl,h⟩)

theorem in_cell (e : Inclusion V E) (t : E.obj) (j : V.obj)
    (m : V.Map f D Y) (r : ∀ u, V.atPair f x u ↔ u = description V A L K i) :
    inBand e A f i t (mask V x j) ↔ Lit E (e.j A) (e.j L) (e.j K) t (e.j j) := by
  unfold inBand BandLit mask
  rw [e.ordered,e.ordered]
  have eq : E.atPair (e.j f) (e.j x) (description E (e.j A) (e.j L) (e.j K) (e.j i)) := by
    simpa only [description,e.ordered] using (e.graph _ _ _).mpr ((r _).mpr rfl)
  constructor
  · rintro (⟨_,h,_⟩|⟨_,h,_⟩|⟨_,_,_,_,_,_,_,_,rfl,h,rfl,rfl,rfl,g,v⟩)
    · exact (zero_ne_one V (e.inj _ _ (ordered_inj (M := E) h).1.symm)).elim
    · exact (one_ne_two V (e.inj _ _ (ordered_inj (M := E) h).1)).elim
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) (ordered_inj (M := E) h).2
    obtain ⟨a,b⟩ := ordered_inj (M := E)
      ((map_at (lift_map e m) eq).symm.trans (map_at (lift_map e m) g))
    obtain rfl := (ordered_inj (M := E) a).2
    obtain rfl := (ordered_inj (M := E) b).1
    exact v
  intro l
  exact .inr (.inr ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,eq,l⟩)

end IU13B2.Dyadic.InternalTree.Loom
