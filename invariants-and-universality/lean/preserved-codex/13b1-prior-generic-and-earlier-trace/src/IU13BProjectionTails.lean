import IU13BProjectionDiagonal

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


def Last (M : ZFCModel.{0}) (n κ R s x : M.obj) :=
  ∃ t j, j = M.succ n ∧ M.mem t R ∧ M.Map t j κ ∧ M.sub s t ∧ M.atPair t n x

theorem tails (d : M.Ordinal κ) (u : Ultra M κ μ) (o : Normal M κ μ)
    (i : M.mem n κ) (T R : M.obj) :
    ∃ B S, M.mem B μ ∧ ∀ x, M.mem x B → ∀ t, M.mem t T → M.Map t n x →
      (Last M n κ R t x ↔ M.mem t S) := by
  obtain ⟨_,r⟩ := M.relate T μ (push n (push κ (M.env R)))
    (fun s => ∀ x y, M.mem x (s 1) → M.mem y (s 1) →
      (Last M (s 2) (s 3) (s 4) (s 0) x ↔ Last M (s 2) (s 3) (s 4) (s 0) y))
      (by unfold Last; sets16410)
  change M.Rel T μ _ (fun t B => ∀ x y, M.mem x B → M.mem y B →
    (Last M n κ R t x ↔ Last M n κ R t y)) at r
  obtain ⟨g,j,k⟩ := select r (by
    intro t _
    obtain ⟨X,h⟩ := M.cut κ (push n (push κ (push R (M.env t))))
      (fun s => Last M (s 1) (s 2) (s 3) (s 4) (s 0)) (by unfold Last; sets16410)
    change ∀ x, M.mem x X ↔ M.mem x κ ∧ Last M n κ R t x at h
    rcases u.decide X (fun _ a => ((h _).mp a).1) with a|⟨Y,a,e⟩
    · exact ⟨X,a,fun _ _ b c => ⟨fun _ => ((h _).mp c).2,fun _ => ((h _).mp b).2⟩⟩
    have z (x) (b : M.mem x Y) : ¬ Last M n κ R t x :=
      fun l => e _ b ((h _).mpr ⟨u.sets _ a _ b,l⟩)
    exact ⟨Y,a,fun _ _ b c => iff_of_false (z _ b) (z _ c)⟩)
  obtain ⟨B,b,z⟩ := diagonal d u o i j
  obtain ⟨S,p⟩ := M.cut T (push g (push n (push κ (M.env R))))
    (fun s => ∃ Y x, M.atPair (s 1) (s 0) Y ∧ M.mem x Y ∧ Last M (s 2) (s 3) (s 4) (s 0) x)
    (by unfold Last; sets16410)
  change ∀ t, M.mem t S ↔ M.mem t T ∧ ∃ Y x, M.atPair g t Y ∧ M.mem x Y ∧ Last M n κ R t x at p
  refine ⟨B,S,b,?_⟩
  intro x a t e l
  have h := z _ a _ e l
  constructor
  · exact fun v => (p _).mpr ⟨e,_,x,(j.2 _ e).2,h,v⟩
  intro m
  obtain ⟨_,Y,y,q,w,v⟩ := (p _).mp m
  rw [←map_at j q] at w
  exact (k _ e _ _ w h).mp v

end IU13B1.Projection
