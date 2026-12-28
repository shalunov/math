import IU13BPriorArranged

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


variable {h : V.obj}

def Contains (V : ZFCModel.{0}) (S H Y f : V.obj) :=
  ∃ B, Count V B ∧ V.sub S B ∧ V.sub B H ∧ Fragment.Closed V H f B ∧
    ∀ x, V.mem x B ↔ V.mem x Y ∧ V.mem x H

theorem inside_closed (ne : V.mem a A) (ha : V.mem a H)
    (s : V.sub S H) (ca : Count V A)
    (c : ∀ x y z, V.mem x A → V.mem y A → V.mem x H → V.mem y H →
      V.mem z H → (V.mem z S ∨ V.atPair f (V.ordered x y) z) → V.mem z A) :
    Contains V S H A f := by
  obtain ⟨B,k⟩ := V.cut A (V.env H) (fun t => V.mem (t 0) (t 1)) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x A ∧ V.mem x H at k
  have sub : V.sub B A := fun _ i => ((k _).mp i).1
  have inc : V.sub B H := fun _ i => ((k _).mp i).2
  refine ⟨B,ZFCModel.trans (sub_bound sub) ca,?_,inc,⟨fun _ v => v,?_⟩,k⟩
  · intro z hz
    exact (k _).mpr ⟨c _ _ _ ne ne ha ha (s _ hz) (.inl hz),s _ hz⟩
  intro x y z hx hy hz w
  exact (k _).mpr ⟨c _ _ _ (sub _ hx) (sub _ hy) (inc _ hx) (inc _ hy) hz (.inr w),hz⟩

def Courses (M : Presentation Ω) (g : Generic Ω G) (S H f : (extension M g).obj) :=
  ∃ T N, Count V N ∧ ∀ X, V.sub T X → ∃ h, Functional V h ∧
    ∀ A Y, V.sub N A → (∀ x y, V.mem x A → V.mem y A → V.mem (V.ordered x y) A) →
    Under V A h → Count (extension M g) Y → LiftedNames M g X A Y →
      Contains (extension M g) S H Y f

theorem courses [Countable V.obj] (M : Presentation Ω) (g : Generic Ω G)
    {S H f a : (extension M g).obj} (r : Fragment.Rule (extension M g) H f)
    (sm : Count (extension M g) S) (sub : (extension M g).sub S H)
    (ne : (extension M g).mem a S) : Courses M g S H f := by
  obtain ⟨F,r'⟩ := registry r sm sub ne
  obtain ⟨H',rfl⟩ := as_name g H
  obtain ⟨F',rfl⟩ := as_name g F
  obtain ⟨a',rfl⟩ := as_name g a
  obtain ⟨p,hp⟩ := g.nonempty
  obtain ⟨Y,k⟩ := assured M H' F' (g.valid _ hp)
  refine ⟨dataSet V Y [a'],dataSet V V.omega [a'],data_count _ (V.refl_bound _),?_⟩
  intro X i
  obtain ⟨h,m,b⟩ := assign M g hp (H := H') (F := F') (X := X) (by
    intro x y n
    obtain ⟨w,t,s⟩ := k x y n
    exact ⟨w,i _ ((data_iff _).mpr (.inl t)),s⟩)
  refine ⟨h,m,?_⟩
  intro A B j pair cl cb names
  have hit : (extension M g).mem (g.name a') B :=
    (names _).mpr ⟨a',i _ ((data_iff _).mpr (.inr (.inr (by simp)))),
      j _ ((data_iff _).mpr (.inr (.inr (by simp)))),rfl⟩
  exact inside_closed hit (sub _ ne) sub cb (computed M g r' b
    (fun _ x => j _ ((data_iff _).mpr (.inl x))) pair cl names)

end IU13B1.Prior
