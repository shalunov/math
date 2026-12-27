import ForcedOneGuest1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {κ θ : Cardinal.{u}}
  {s : Scene M B} {n : ℕ} {ρ : Assign S.{u}}
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

/-- Every product edge on this very graph remains an edge with the
inputs exchanged and the output held fixed. -/
def Fml.commutes (m : Term B) : Fml B :=
  .forallV fun x => .forallV fun y => .forallV fun z =>
    .imp (.op m x y z) (.op m y x z)

def Here.commutes (s : Scene M B) (m : S.{u}) :=
  ∀ x ∈ s.V, ∀ y ∈ s.V, ∀ z ∈ s.V, Here.op s m x y z → Here.op s m y x z

theorem Runs.commutes {m : Term B} {m₀ : S.{u}} (h : Read s n ρ m m₀) :
    Runs s n ρ (.commutes m) (Here.commutes s m₀) :=
  Runs.forallV fun _ => Runs.forallV fun _ => Runs.forallV fun _ =>
    Runs.imp (Runs.op h.wk.wk.wk Read.here.wk.wk Read.here.wk Read.here)
      (Runs.op h.wk.wk.wk Read.here.wk Read.here.wk.wk Read.here)

/-- The projection of the additive group structure of the original guest.
No argument about the exponent is needed. -/
theorem commutesOfMetricGuest {g : Weight.Raw.{u}} {D Z : S.{u}}
    (w : Images.MetricGuest s.V s.N g D Z) : Here.commutes s g.mul :=
  fun _ _ _ _ _ _ => w.comm

theorem Here.guestCommutes {T K X e m r o D Z : S.{u}}
    (g : Here.guest s T K X e m r o D Z) : Here.commutes s m :=
  g.2.2.1.1

theorem Here.omittedCommutes {T K X e m r o D Z : S.{u}}
    (g : Here.omittedGuest s T K X e m r o D Z) : Here.commutes s m :=
  g.2.2.1.1

/-- The original translation clause already tests commutation first.
The following identity exposes it alongside the period in both
interpretations of the formula, before introducing any quantifiers. -/
theorem Fml.expose (a b c d e p : Fml B) :
    let g := both a (both b (both (both c d) e))
    both g (both c p) = both g p := by
  intro g
  have h (i : ℕ) (x : Assign (Name B)) : g.val i x ≤ c.val i x :=
    inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))
  have k : (both g (both c p)).val = (both g p).val := by
    funext i x
    change g.val i x ⊓ (c.val i x ⊓ p.val i x) = g.val i x ⊓ p.val i x
    rw [← inf_assoc,inf_eq_left.mpr (h i x)]
  have l : @Fml.run B _ (both g (both c p)) = @Fml.run B _ (both g p) := by
    funext M s i x
    exact propext ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,t.1.2.2.1.1,t.2⟩⟩
  suffices ∀ u v : Fml B, u.val = v.val → @u.run = @v.run → u = v from this _ _ k l
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl
  rfl

theorem Fml.omittedLaw (T K X e m r o D Z : Term B) (q : ℕ) :
    both (omittedGuest T K X e m r o D Z) (both (commutes m) (period q X e m)) =
    both (omittedGuest T K X e m r o D Z) (period q X e m) := by
  unfold omittedGuest translation commutes
  exact expose _ _ _ _ _ _

end IU1795.Forcing
end
