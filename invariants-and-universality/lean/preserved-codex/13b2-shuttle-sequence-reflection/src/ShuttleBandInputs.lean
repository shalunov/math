import ShuttleBandDown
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

theorem compiled_band (a : Circuit V X Y Z F) (h : V.mem i X)
    (c : compiled V X Y K π i k) (b : V.Map k (C V) D) (u : Count V U) (l : V.sub U (C V)) :
    Band V U (V.succ X) k i := by
  refine ⟨u,succ_small a.1,(V.mem_succ _ _).mpr (.inl h),?_⟩
  intro x w
  obtain ⟨L',K',q,v⟩ := c _ (l _ w)
  obtain ⟨R,g,t⟩ := section_rank a q
  refine ⟨L',K',R,g,t,fun z => ⟨fun y => (map_at b y).symm.trans v,?_⟩⟩
  intro y
  rw [y,←v]
  exact (b.2 _ (l _ w)).2

theorem small_inputs (w : Count V A) :
    ∃ U, Count V U ∧ ∀ x, V.mem x U ↔ V.mem x A ∧ V.mem x (C V) := by
  obtain ⟨U,b⟩ := V.cut A (V.env (C V)) (fun s => V.mem (s 0) (s 1)) (by int16410)
  exact ⟨U,trans (sub_bound (fun _ x => ((b _).mp x).1)) w,b⟩

theorem old_marks {r' v' H' : E.obj} (w : OnOld V Q₀ R₀ G e r' v' H') (B : V.obj) :
    ∃ Z, ∀ x y, V.mem x (C V) → rootValue V Q₀ R₀ G x y →
      (E.mem (e.j x) Z ↔ V.atPair B x y) := by
  obtain ⟨Z,z⟩ := E.cut (e.j (C V)) (push v' (E.env (e.j B))) (fun s =>
    ∃ y, E.atPair (s 1) (s 0) y ∧ E.atPair (s 2) (s 0) y) (by int16410)
  change ∀ x, E.mem x Z ↔ E.mem x (e.j (C V)) ∧ ∃ y, E.atPair v' x y ∧ E.atPair (e.j B) x y at z
  refine ⟨Z,?_⟩
  intro x y l u
  have d := (w.2.2.2.2 _ _ l).mp u
  have m := w.2.1.1
  refine (z _).trans ⟨?_,fun v => ⟨(e.mem _ _).mpr l,_,(m.2 _ (old_real e l)).2,?_⟩⟩
  · rintro ⟨_,t,g,h⟩
    rw [←map_at m g,d] at h
    exact (e.graph _ _ _).mp h
  rw [d]
  exact (e.graph _ _ _).mpr v

end IU13B2.Dyadic.InternalTree.Loom
