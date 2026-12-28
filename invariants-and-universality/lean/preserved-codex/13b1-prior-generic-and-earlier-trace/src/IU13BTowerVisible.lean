import IU13BTowerTables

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


def Test (M : ZFCModel.{0}) (F d x κ P L : M.obj) :=
  ∃ ρ, real M ρ ∧ Fits M F d ρ x P L ∧ Complete M F ρ κ P L

theorem recognized (z : Index M F d π κ μ P L) (k : Grid M π)
    (m : M.Map d F M.omega) (v : M.InjOn d F)
    (o : M.Ordinal κ) (u : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) :
    Test M F d x κ P L ↔ ∃ f, Falling M F d x κ f := by
  constructor
  · rintro ⟨ρ,_,b,c⟩
    obtain ⟨i,t,y⟩ := slices M F d
    obtain ⟨B,j,p,e,r⟩ := demands t κ d x
    obtain rfl : B = P := M.laws.ext _ _ fun a => (p a).trans (z.1 a).symm
    obtain ⟨f,j₀,g⟩ := c i j t e fun n h =>
      ⟨bound (y _ h) m v,b n h _ _ (y _ h) (r n h)⟩
    refine ⟨f,j₀,?_⟩
    intro i' j' hi hj x₀ x₁ ch
    obtain ⟨n,h,q⟩ := pair_index m hi hj
    obtain ⟨si,sj⟩ := q _ (y _ h)
    obtain ⟨p',a',s',l'⟩ := g _ h
    rw [map_at j₀ (s' _ (a'.2 _ si).2),map_at j₀ (s' _ (a'.2 _ sj).2)]
    exact ((r n h _).mp l').2 _ _ si sj x₀ x₁ ch _ _ (a'.2 _ si).2 (a'.2 _ sj).2
  intro v'
  obtain ⟨ρ,a',b',c'⟩ := (weak k m v o u l w).mpr v'
  exact ⟨_,a',z.fits a' c',z.complete a' b'⟩

theorem local_test (z : Index M F d π κ μ P L)
    (m : M.Map d F M.omega) (q : Slice M F d n A)
    (h : real M ρ) (g : real M s)
    (bits : ∀ i j, M.mem i n → M.mem j n → (Bit M π ρ i j ↔ Bit M π s i j))
    (same : ∀ i, M.mem i n → (M.mem i x ↔ M.mem i y)) :
    (∀ R, Demand M M.omega (M.power P) A d x R → M.atPair L (M.ordered ρ A) R) ↔
    (∀ R, Demand M M.omega (M.power P) A d y R → M.atPair L (M.ordered s A) R) := by
  have sub : M.sub A F := fun _ b => ((q _).mp b).1
  apply forall_congr'
  intro R
  rw [finite_demand q m same]
  apply imp_congr_right
  intro r
  have sr : M.sub R (M.power P) := fun _ b => ((r _).mp b).1
  rw [z.2 _ _ _ h sub sr,z.2 _ _ _ g sub sr]
  exact finite_row q m bits

end IU13B1.Towers
