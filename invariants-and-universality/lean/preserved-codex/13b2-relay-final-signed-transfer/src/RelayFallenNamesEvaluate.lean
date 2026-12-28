import RelayFallenNamesProvision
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

open IU11121.Hull

theorem evaluate_checked (t : V.isTrans U) (m : V.mem x U)
    (a : V.mem u U) (h : Checked V P x u) (b : V.mem q B) (p : V.mem q P) :
    interpret V B u = x := by
  obtain ⟨R,g,v⟩ := Read.evaluate t B
  have k (i) (j : V.mem i U) : V.app g i = interpret V B i :=
    (interprets _ _ _).choose_spec _ _ _ v j
  obtain ⟨D,z⟩ := V.cut U (push U (push P (V.env g))) (fun s =>
    ∃ y, V.mem y (s 1) ∧ Checked V (s 2) (s 0) y ∧ ¬ V.atPair (s 3) y (s 0)) (by
      apply D.some
      apply D.both (D.atom V 0 2)
      apply D.both (dChecked V 3 1 0)
      int16410)
  change ∀ i, V.mem i D ↔ V.mem i U ∧ ∃ y, V.mem y U ∧ Checked V P i y ∧ ¬ V.atPair g y i at z
  by_contra n
  have i := (z _).mpr ⟨m,u,a,h,fun j => n ((k _ a).symm.trans (map_at v.map j))⟩
  obtain ⟨c,l,w⟩ := V.laws.foundation D (fun e => V.laws.empty_spec _ (e ▸ i))
  obtain ⟨j,r,d,f,s⟩ := (z _).mp l
  have eq (i y) (e : V.mem i c) (m : V.mem y U) (a : Checked V P i y) : V.app g y = i := by
    by_contra n'
    exact w _ e ((z _).mpr ⟨t _ j _ e,y,m,a,fun x => n' (map_at v.map x)⟩)
  have u' : V.app g r = c := by
    apply V.laws.ext
    intro y
    rw [v.rule _ d]
    constructor
    · rintro ⟨y',⟨p',_,m'⟩,rfl⟩
      obtain ⟨i',k',z'⟩ := from_label f m'
      rw [eq _ _ k' (Fragment.components t (t _ d _ m')).1 z']
      exact k'
    intro e
    obtain ⟨i',m',z'⟩ := to_label f e
    exact ⟨_,⟨q,b,z' _ p⟩,eq _ _ e (Fragment.components t (t _ d _ (z' _ p))).1 m'⟩
  apply s
  simpa only [u'] using (v.map.2 _ d).2

end IU13B2.Dyadic.InternalTree.Loom
