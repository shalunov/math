import IU13BProjectionCells

namespace IU13B1.Projection
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}


theorem rescale_test (d₀ : M.Ordinal κ) (u : Ultra M κ μ) (x₀ : M.mem X μ) :
    (∃ f, Falling M F d x X f) ↔ ∃ f, Falling M F d x κ f := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,h.raise (u.sets _ x₀)⟩
  rintro ⟨f,h⟩
  obtain ⟨a,t⟩ := long d₀ u x₀
  obtain ⟨g,w,b,_⟩ := rescale t (u.sets _ x₀) h
  exact ⟨g,b,w.2⟩

theorem certificate_change (d₀ : M.Ordinal κ) (u : Ultra M κ μ) (x₀ : M.mem X μ) :
    Certificate M X F d k r x y a ↔ Certificate M κ F d k r x y a := by
  unfold Certificate
  apply exists_congr
  intro z
  constructor
  · rintro ⟨f,b,h⟩
    obtain ⟨g,t⟩ := (rescale_test d₀ u x₀ (F := F) (d := d) (x := z)).mp ⟨_,h⟩
    exact ⟨g,b,t⟩
  rintro ⟨g,b,h⟩
  obtain ⟨f,t⟩ := (rescale_test d₀ u x₀ (F := F) (d := d) (x := z)).mpr ⟨_,h⟩
  exact ⟨f,b,t⟩

theorem replay_change (d₀ : M.Ordinal κ) (a₁ : Ultra M κ μ) (x₀ : M.mem X μ) :
    Replay M X F d k r s x e u v ↔ Replay M κ F d k r s x e u v := by
  unfold Replay Choices
  simp only [certificate_change d₀ a₁ x₀,rescale_test d₀ a₁ x₀]

def Correct (M : ZFCModel.{0}) (X F d k r s Q : M.obj) :=
  ∀ x e u v, real M x → real M e → real M u → real M v →
    (M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      M.sub u e ∧ M.sub v e ∧ Replay M X F d k r s x e u v) ∧
    (¬M.atPair Q (M.ordered x e) (M.ordered u v) ↔
      ¬M.sub u e ∨ ¬M.sub v e ∨ Stops M e ∨ Replay M X F d k s r x e u v)

theorem correct (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (d₀ : M.Card κ) (l : M.mem M.omega κ) (a₁ : Ultra M κ μ) (x₀ : M.mem X μ)
    (a : Outcomes M F d k r s Q) : Correct M X F d k r s Q := by
  intro x e u v hx he hu hv
  simp only [replay_change d₀.1 a₁ x₀]
  exact signs w m inj wf c (measurable ⟨d₀,l,_,a₁⟩) a hx he hu hv

theorem indiscernibles (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (z : IU13B1.Large.Measurable M κ)
    (a : Outcomes M F d k r s Q) (b : Outcomes M F d k s r J) :
    ∃ μ, Ultra M κ μ ∧ Normal M κ μ ∧
      (∀ X, M.mem X μ → Correct M X F d k r s Q ∧ Correct M X F d k s r J) ∧
      ∀ β T f g, M.mem β κ → M.Map f β T → M.Map g β M.omega →
        ∃ X, M.mem X μ ∧ (∀ i, M.mem i β → Solid M (M.app g i) (M.app f i) X) ∧
          Correct M X F d k r s Q ∧ Correct M X F d k s r J := by
  obtain ⟨d₀,l,_,u⟩ := z
  obtain ⟨μ,h,o⟩ := normalization u l
  have y := fun X (x₀ : M.mem X μ) => And.intro (correct w m inj wf c d₀ l h x₀ a)
    (correct w m inj wf c d₀ l h x₀ b)
  refine ⟨μ,h,o,y,?_⟩
  intro β T f g i j l'
  obtain ⟨X,x,q⟩ := concert d₀.1 h o l i j l'
  exact ⟨X,x,q,y X x⟩

end IU13B1.Projection
