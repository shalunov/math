module
public import StrictNormalDimension14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Normal14
open Count.HP.Path
variable {n : ℕ} {V : Set (Point n)} {R : Point n → Prop}

/-- The regularity clause on a window follows at *every* center,
even when the center is singular or on a boundary of an auxiliary chart. -/
theorem window_regular (hc : ClosedG V) (hi : Irred V) (reg : ∃ f, Principal V (RegularAt V) f)
    (W : Window V R) : ∀ j, ∃ᶠ q in 𝓝[V] (W.v j), GoodRegular V q :=
  fun j => frequent_regular_of_principal hc hi reg (W.sub j (W.test j))

def BareWindows :=
  ∀ (n : ℕ), 0<n → ∀ (V : Set (Point n)) (R : Point n → Prop) f,
    Surface V → Strict V → SelectorRanks V → Request V R → Principal V R f →
    Nonempty (Window V R)

theorem geometry_iff_bare (regular : ∀ {n} {V : Set (Point n)}, Surface V →
    ∃ f, Principal V (RegularAt V) f) : StrictGeometry ↔ BareWindows := by
  constructor
  · intro h n hn V R f hv st ranks req prin
    obtain ⟨w,_⟩ := h n hn V R f hv st ranks req prin
    exact ⟨w⟩
  · intro h n hn V R f hv st ranks req prin
    obtain ⟨w⟩ := h n hn V R f hv st ranks req prin
    exact ⟨w,.of_forall (window_regular hv.1.1 hv.1.2.1 (regular hv) w)⟩
end EAC.ResultI.Normal14
end
