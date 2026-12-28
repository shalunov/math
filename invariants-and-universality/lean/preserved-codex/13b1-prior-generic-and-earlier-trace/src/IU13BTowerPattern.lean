import IU13BTowerRealize

namespace IU13B1.Towers
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}


def Form (M : ZFCModel.{0}) (A κ n p f : M.obj) :=
  M.Map p A n ∧ ∃ s, Rising M s n κ ∧ Change M s p f

/-- The decision at a finite pattern depends on the pattern alone. The
original ordinal values need not occur at other uses of this cell. -/
theorem invariant (o : M.Ordinal κ) (u : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (hn : M.mem n M.omega)
    (e : M.Map f A κ) (p₀ : Form M A κ n p f)
    (g₁ : Form M A κ n p g) (r₀ : Big M κ μ A f R) : Big M κ μ A g R := by
  obtain ⟨j,s,b,c⟩ := p₀
  obtain ⟨_,t,y,h⟩ := g₁
  obtain ⟨S,r⟩ := coloring M R κ j
  obtain ⟨X,m,k⟩ := ramsey o u l w n hn S
  obtain ⟨Y,q₁,q⟩ := r₀
  obtain ⟨Z,v,x,z⟩ := u.inter _ _ m q₁
  obtain ⟨a,t₁⟩ := long o u v
  obtain ⟨r₁,r₂,r₃⟩ := compose_rising b (t₁.weaken x)
  obtain ⟨f₁,i₀,i₁⟩ := compose e (widen t₁.1 (u.sets _ v))
  have pos := (r _ (widen r₂.1 (u.sets _ m)) _ i₀ (commute t₁.1 c i₁ r₃)).mpr
    (q _ _ (t₁.weaken z) i₀ i₁)
  refine ⟨_,m,?_⟩
  intro b₁ g₂ rs m₂ h₂
  obtain ⟨s₀,q₀,q₂⟩ := compose_rising y rs
  exact (r _ (widen q₀.1 (u.sets _ m)) _ m₂ (commute rs.1 h h₂ q₂)).mp
    ((k _ _ r₂ q₀).mp pos)

def Cell (M : ZFCModel.{0}) (A κ μ n p R : M.obj) :=
  ∃ f, M.Map f A κ ∧ Form M A κ n p f ∧ Big M κ μ A f R

theorem cell (o : M.Ordinal κ) (u : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (hn : M.mem n M.omega) (e : M.Map f A κ)
    (p₀ : Form M A κ n p f) :
    Cell M A κ μ n p R ↔ Big M κ μ A f R := by
  exact ⟨fun ⟨_,y,h,j⟩ => invariant o u l w hn y h p₀ j, fun h => ⟨f,e,p₀,h⟩⟩

end IU13B1.Towers
