import IU13BTowerFamily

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


def Index (M : ZFCModel.{0}) (F d π κ μ P L : M.obj) :=
  M.Product F κ P ∧ ∀ ρ A R, real M ρ → M.sub A F → M.sub R (M.power P) →
    (M.atPair L (M.ordered ρ A) R ↔ Row M κ μ d π ρ A R)

theorem index (m : M.Map d F M.omega) (π κ μ : M.obj) :
    ∃ P L, Index M F d π κ μ P L := by
  obtain ⟨L,P,T,p,t,r⟩ := table m π κ μ
  refine ⟨P,L,p,?_⟩
  intro ρ A R a b c
  rw [r.2 _ _ ((t _).mpr ⟨_,_,a,(M.laws.power_spec _ _).mpr b,rfl⟩)
    ((M.laws.power_spec _ _).mpr c)]
  constructor
  · rintro ⟨_,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact h
  exact fun z => ⟨_,_,rfl,z⟩

def Fits (M : ZFCModel.{0}) (F d ρ x P L : M.obj) :=
  ∀ n, M.mem n M.omega → ∀ A R, Slice M F d n A →
    Demand M M.omega (M.power P) A d x R → M.atPair L (M.ordered ρ A) R

def Complete (M : ZFCModel.{0}) (F ρ κ P L : M.obj) :=
  ∀ i j, M.Map i M.omega (M.power F) → M.Map j M.omega (M.power (M.power P)) →
    (∀ n, M.mem n M.omega → M.AtMost (M.app i n) n ∧
      M.atPair L (M.ordered ρ (M.app i n)) (M.app j n)) →
    ∃ g, M.Map g F κ ∧ ∀ n, M.mem n M.omega →
      ∃ p, M.Map p (M.app i n) κ ∧ M.sub p g ∧ M.mem p (M.app j n)

theorem Index.fits (z : Index M F d π κ μ P L) (v : real M ρ) (a : Accept M F d π ρ x κ μ) :
    Fits M F d ρ x P L := by
  intro n hn A R t r
  exact (z.2 ρ A R v (fun _ b => ((t _).mp b).1) (fun _ b => ((r _).mp b).1)).mpr
    (a n hn A t _ _ z.1 r)

theorem Index.complete (z : Index M F d π κ μ P L) (v : real M ρ)
    (a : Stable M F d π ρ κ μ) : Complete M F ρ κ P L := by
  intro i j t r h
  exact a _ _ _ t r fun n b => ⟨(h n b).1,(z.2 _ _ _ v
    ((M.laws.power_spec _ _).mp (t.2 _ b).1) ((M.laws.power_spec _ _).mp (r.2 _ b).1)).mp
       (h n b).2⟩

end IU13B1.Towers
