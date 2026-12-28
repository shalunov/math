import IU13BTowerDemand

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

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}


/-- The coordinate test can see only the prescribed finite part of the
comparison table and the presence bits of the corresponding tree nodes. -/
def Accept (M : ZFCModel.{0}) (F d π ρ x κ μ : M.obj) :=
  ∀ n, M.mem n M.omega → ∀ A, Slice M F d n A →
    ∀ P R, M.Product F κ P → Demand M M.omega (M.power P) A d x R → Row M κ μ d π ρ A R

theorem accepts (u : Ultra M κ μ) (h : Falling M F d x κ f) (e : Diagram M d π ρ F f) :
    Accept M F d π ρ x κ μ := by
  intro n _ A q P R p r
  have s : M.sub A F := fun _ j => ((q _).mp j).1
  obtain ⟨g,j,b⟩ := Wadge.restrict_map h.1 s
  obtain ⟨X,v⟩ := u.nonempty
  refine ⟨_,j,e.sub s h.1 j b,X,v,?_⟩
  intro a y m l c
  apply (r y).mpr
  constructor
  · apply (M.laws.power_spec _ _).mpr
    intro w e₁
    obtain ⟨i,k,rfl⟩ := l.1 _ e₁
    exact (p _).mpr ⟨_,_,s _ k,(l.2 _ k).1,rfl⟩
  intro i z hi hz pi' pz ch u' v' g₁ g₂
  obtain ⟨x₁,x₂,x₃⟩ := c _ _ (j.2 _ hi).2
  obtain ⟨y₁,y₂,y₃⟩ := c _ _ (j.2 _ hz).2
  rw [←map_at l g₁,←map_at l g₂,map_at l x₃,map_at l y₃]
  apply m.2 _ _ _ _ y₂ x₂
  rw [←map_at h.1 (b _ (j.2 _ hi).2),←map_at h.1 (b _ (j.2 _ hz).2)]
  exact h.2 _ _ (s _ hi) (s _ hz) pi' pz ch

theorem extract (m : M.Map d F M.omega) (v : M.InjOn d F)
    (s : Stable M F d π ρ κ μ) (h : Accept M F d π ρ x κ μ) :
    ∃ f, Falling M F d x κ f := by
  obtain ⟨i,l,a₀⟩ := slices M F d
  obtain ⟨P,j,p,e,r⟩ := demands l κ d x
  obtain ⟨f,t,g⟩ := s i j _ l e fun n b =>
    ⟨bound (a₀ _ b) m v,h n b _ (a₀ _ b) _ _ p (r n b)⟩
  refine ⟨f,t,?_⟩
  intro u w hu hw vu vw ch
  obtain ⟨n,b,k⟩ := pair_index m hu hw
  obtain ⟨a₁,b₁⟩ := k _ (a₀ _ b)
  obtain ⟨q,mq,sub,good⟩ := g _ b
  rw [map_at t (sub _ (mq.2 _ a₁).2),map_at t (sub _ (mq.2 _ b₁).2)]
  exact ((r n b _).mp good).2 _ _ a₁ b₁ vu vw ch _ _ (mq.2 _ a₁).2 (mq.2 _ b₁).2

end IU13B1.Towers
