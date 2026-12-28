import ShuttleBoundedSigns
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

structure SignSequence (V : ZFCModel.{0}) (n m f g k : V.obj) : Prop where
  pos : V.Map f n V.omegaOne
  neg : V.Map g m V.omegaOne
  tests : constraints V n ∧ constraints V m
  seq : V.Map k V.omegaOne (C V)
  law : ∀ a, V.mem a V.omegaOne → indexedSigns V n m f g a (V.app k a)

theorem sequence_exists (w : UniformLevel V X i n m) (e : Inclusion V E)
    {t' : E.obj} (h : bothSigns E (e.j n) (e.j m) t' E.omega)
    (c : V.AtMost n V.omegaOne) (d : V.AtMost m V.omegaOne) :
    ∃ f g k, SignSequence V n m f g k := by
  obtain ⟨f,y,j⟩ := c
  obtain ⟨g,z,l⟩ := d
  obtain ⟨R,r⟩ := V.relate V.omegaOne (C V) (push n (push m (push f (V.env g))))
    (fun s => indexedSigns V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by
      unfold indexedSigns beforeIndex
      repeat first | apply dTestPoint | apply D.atPair | apply D.both | apply D.some | apply D.neg | apply D.imp | apply D.every | apply D.atom)
  change V.Rel V.omegaOne (C V) R (indexedSigns V n m f g) at r
  have good (a) (v : V.mem a V.omegaOne) :
      ∃ t, V.mem t (C V) ∧ indexedSigns V n m f g a t := by
    obtain ⟨N,b,c,u⟩ := small_before y j v
    obtain ⟨M,B,D,p⟩ := small_before z l v
    have q : bothSigns E (e.j N) (e.j M) t' E.omega :=
      ⟨h.1,fun _ x => h.2.1 _ ((transferSub _ _ _).mpr b _ x),
        fun _ x => h.2.2 _ ((transferSub _ _ _).mpr B _ x)⟩
    obtain ⟨t,k,t₁,t₂⟩ := (w.restrict b B).descend e q c D
    exact ⟨_,(V.laws.power_spec _ _).mpr k,fun _ a => t₁ _ ((u _).mpr a),
      fun _ a => t₂ _ ((p _).mpr a)⟩
  obtain ⟨k,t,s⟩ := select r good
  refine ⟨f,g,k,y,z,⟨?_,?_⟩,t,s⟩
  · intro x u
    obtain ⟨_,_,_,_,a,b⟩ := w.2.2 _ (.inl u)
    exact ⟨_,_,_,_,_,_,a,w.2.1,b⟩
  intro x u
  obtain ⟨_,_,_,_,a,b⟩ := w.2.2 _ (.inr u)
  exact ⟨_,_,_,_,_,_,a,w.2.1,b⟩

end IU13B2.Dyadic.InternalTree.Loom
