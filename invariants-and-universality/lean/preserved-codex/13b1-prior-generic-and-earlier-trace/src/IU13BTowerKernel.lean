import IU13BTowerNumber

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


/-- A row is selected using only a diagram of relative order and the
finite index set. There is no global ordinal labeling in this definition. -/
def Row (M : ZFCModel.{0}) (κ μ d π ρ A R : M.obj) :=
  ∃ y, M.Map y A κ ∧ Diagram M d π ρ A y ∧ Big M κ μ A y R

theorem row_iff (o : M.Ordinal κ) (u : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (j : M.Map f A κ) (b₀ : Diagram M d π ρ A f)
    (m : M.AtMost A n) (hn : M.mem n M.omega) :
    Row M κ μ d π ρ A R ↔ Big M κ μ A f R := by
  obtain ⟨t,p,i,v,r,e⟩ := numbered o b₀ j m hn
  constructor
  · rintro ⟨z,y,q,h⟩
    exact invariant o u l w i y (expand o v r e y q) (expand o v r e j b₀) h
  exact fun h => ⟨_,j,b₀,h⟩

theorem kernel (o : M.Ordinal κ) (u : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (e : M.Map f F κ) (b₀ : Diagram M d π ρ F f)
    (s : M.sub A F) (m : M.AtMost A n) (hn : M.mem n M.omega) :
    Row M κ μ d π ρ A R ↔ At M κ μ A f R := by
  obtain ⟨g,t,v⟩ := Wadge.restrict_map e s
  exact (row_iff o u l w t (b₀.sub s e t v) m hn).trans (at_iff e t v).symm

def Stable (M : ZFCModel.{0}) (F d π ρ κ μ : M.obj) :=
  ∀ i j Y, M.Map i M.omega (M.power F) → M.Map j M.omega Y →
    (∀ n, M.mem n M.omega → M.AtMost (M.app i n) n ∧ Row M κ μ d π ρ (M.app i n) (M.app j n)) →
    ∃ g, M.Map g F κ ∧ ∀ n, M.mem n M.omega →
      ∃ p, M.Map p (M.app i n) κ ∧ M.sub p g ∧ M.mem p (M.app j n)

theorem stable (o : M.Ordinal κ) (u : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (e : M.Map f F κ) (b₀ : Diagram M d π ρ F f) :
    Stable M F d π ρ κ μ := by
  intro i j Y im jm rows
  obtain ⟨a,h,v⟩ := uniform o u w im jm (f := f) fun n hn =>
    (kernel o u l w e b₀ ((M.laws.power_spec _ _).mp (im.2 _ hn).1)
      (rows _ hn).1 hn).mp (rows _ hn).2
  obtain ⟨g,t,q⟩ := compose e h.1
  exact ⟨_,t,v _ t q⟩

end IU13B1.Towers
