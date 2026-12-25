import BGMeasured
import BHNormalize

noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks
open _root_.Blocks.Names Cardinal
variable {T : Set Law} {n : ℕ} {D : Type} [CommGroup D]
    (Ω : Set (Profile T n ℵ₀ Labels D)) (e : ℝ ≃ᵐ Labels) (w : ∀ m, ℕ → Local T ℵ₀ m)

def chart : Cover (Lower Ω) := fun m v j => lower Ω (expand T ℵ₀ (e ∘ v) (w m j))

def rep (x : RawName) : Host Ω :=
  letters Ω (expand T ℵ₀ (e ∘ cut x.1.1 x) (w x.1.1 x.1.2))
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end
