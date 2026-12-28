import ShuttleLabels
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

theorem eval_digit (k : localLabels V P T) (m : V.mem p F) (a : V.mem p P)
    (t : V.mem i V.omega) (b : V.atPair T i u) : interpret V F u = i := by
  obtain ⟨H,l,o⟩ := ground_transitive_cover V T
  obtain ⟨_,v,d⟩ := Read.evaluate l F
  have row {x y} (r : V.atPair T x y) : V.atPair v y (interpret V F y) := by
    have w := (Fragment.components l (l _ o _ r)).2
    rw [interpret,←(interprets _ _ _).choose_spec _ _ _ d w]
    exact (d.map.2 _ w).2
  obtain ⟨B,q⟩ := V.cut V.omega (push T (V.env v))
    (fun s => ∃ y z, V.atPair (s 1) (s 0) y ∧ V.atPair (s 2) y z ∧ z ≠ s 0) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x V.omega ∧ ∃ y z, V.atPair T x y ∧ V.atPair v y z ∧ z ≠ x at q
  have bad {x y} (h : V.mem x V.omega) (r : V.atPair T x y) (s : interpret V F y ≠ x) :=
    (q _).mpr ⟨h,y,_,r,row r,s⟩
  by_contra n
  obtain ⟨x,h,g⟩ := V.laws.foundation _ (nonempty_set (bad t b n))
  obtain ⟨x₀,y,z,r,e,u₀⟩ := (q x).mp h
  have step (i j) (i₀ : V.mem i x) (d : V.atPair T i j) : interpret V F j = i :=
    Classical.byContradiction fun l => g i i₀ (bad (V.omega_ord.1 _ x₀ _ i₀) d l)
  apply u₀
  rw [←map_at d.map e,map_at d.map (row r)]
  apply V.laws.ext
  intro w
  rw [Rise.interpret_iff]
  constructor
  · rintro ⟨j,⟨_,_,c⟩,rfl⟩
    obtain ⟨i,y₀,i₀⟩ := (k.2 _ _ x₀ r).2 _ _ c
    exact (step i j y₀ i₀).symm ▸ y₀
  intro i₀
  obtain ⟨j,u',r'⟩ := (k.2 _ _ x₀ r).1 _ _ i₀ a
  exact ⟨j,⟨p,m,r'⟩,step _ _ i₀ u'⟩

end IU13B2.Dyadic.InternalTree.Loom
