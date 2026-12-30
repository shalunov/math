import B2BandProjection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

theorem orderGraph_band (h : lineModel V X b Y) (u : V.Product Y Y H)
    (m : V.Map F Y Y) (z : borelOn V H (orderPlaneOpen V Y H) F)
    (a : borelOn V Y (orderLineOpen V Y) A) (d : bandClamp V Y b U K) (l : lineOpen V Y b U)
    (s₀ : basedSigma V Y W) (o : ∀ O, orderLineOpen V Y O → V.mem O W) :
    ∃ D, V.mem D W ∧ ∀ x, V.mem x U → (V.mem x D ↔ V.mem (V.app F x) A) := by
  obtain ⟨π,g₀⟩ := grid_exists V
  obtain ⟨f,k,j,p,q⟩ := projection_charts g₀
  obtain ⟨w,n,e,t⟩ := d.firstProjection h p o
  have band := pull_event (continuous_borel p) (l.event h)
  have ab := h.pullUnary q a
  have graph := band.both (h.pullPlane u p q z)
  obtain ⟨B,b₀,y⟩ := graph.both ab
  obtain ⟨L,l₀,v⟩ := graph.both ab.neg
  obtain ⟨D,c,r,r'⟩ := image_separation_on s₀ n e b₀ l₀ (by
    intro x y₀ i k₀ eq
    have p₀ := b₀.1 _ i
    have q₀ := l₀.1 _ k₀
    obtain ⟨⟨c₀,c₁⟩,b₁⟩ := (y _ p₀).mp i
    obtain ⟨⟨d₀,d₁⟩,l₁⟩ := (v _ q₀).mp k₀
    rw [t _ p₀ c₀,t _ q₀ d₀] at eq
    have eq' := (map_at m c₁).symm.trans ((congrArg (V.app F) eq).trans (map_at m d₁))
    exact l₁ (eq' ▸ b₁))
  refine ⟨_,c,?_⟩
  intro x i
  have x₀ := l.1 _ i
  have y₀ := m.2 _ x₀
  obtain ⟨z,r₀,r₁,r₂⟩ := j.onto g₀ (h.1.sub _ (h.sub _ x₀)) (h.1.sub _ (h.sub _ y₀.1))
  have e₁ := (congrArg (V.app b) r₁).trans (h.fixed x₀)
  have e₂ := (congrArg (V.app b) r₂).trans (h.fixed y₀.1)
  have e₃ := (t _ r₀ (e₁.symm ▸ i)).trans e₁
  have left := y _ r₀
  have right := v _ r₀
  simp only [e₁,e₂] at left right
  constructor
  · intro c₀
    by_contra g
    exact r' _ (right.mpr ⟨⟨i,y₀.2⟩,g⟩) (e₃.symm ▸ c₀)
  intro c₀
  exact e₃ ▸ r _ (left.mpr ⟨⟨i,y₀.2⟩,c₀⟩)

end IU13B2.Dyadic.InternalTree.Loom
