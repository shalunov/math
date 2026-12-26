import GenericComparison

/-! Reading the actual valuation graph in the extension and transporting
ground pairs and their entries through the transitive inclusion. -/
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU16410.NameProof
variable (E : CohenExtension.{u})

theorem lift_mem (x a : E.ground.obj) :
    E.extension.mem (E.includeGround x) (E.includeGround a) ↔ E.ground.mem x a := by
  rw [E.membership]
  exact ⟨by rintro ⟨y,hy,h⟩; exact E.injective _ _ h ▸ hy, fun h => ⟨_,h,rfl⟩⟩

theorem lift_pair (x y : E.ground.obj) :
    E.includeGround (E.ground.pair x y) = E.extension.pair (E.includeGround x) (E.includeGround y) := by
  apply E.extension.laws.ext
  intro z
  rw [E.membership,E.extension.laws.pair_spec]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ((E.ground.laws.pair_spec _ _ _).mp ha).imp
      (congrArg E.includeGround) (congrArg E.includeGround)
  · rintro (rfl|rfl)
    · exact ⟨_,(E.ground.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
    · exact ⟨_,(E.ground.laws.pair_spec _ _ _).mpr (.inr rfl),rfl⟩

theorem lift_ord (x y : E.ground.obj) :
    E.includeGround (E.ground.ordered x y) =
      E.extension.ordered (E.includeGround x) (E.includeGround y) := by
  simp only [Sets.ordered, Sets.singleton, lift_pair]

theorem lift_entry (f x y : E.ground.obj) :
    E.extension.atPair (E.includeGround f) (E.includeGround x) (E.includeGround y) ↔
      E.ground.atPair f x y := by
  rw [Sets.atPair, ← lift_ord, lift_mem]
  exact Iff.rfl

theorem lift_cell (T σ x p : E.ground.obj) :
    Cell E.extension (E.includeGround T) (E.includeGround σ) (E.includeGround x) (E.includeGround p) ↔
    Cell E.ground T σ x p := by
  rw [Cell, ← lift_ord, lift_entry]
  exact Iff.rfl

theorem lift_trans {D} (h : E.ground.isTrans D) : E.extension.isTrans (E.includeGround D) := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := (E.membership _ _).mp hx
  obtain ⟨j,hj,rfl⟩ := (E.membership _ _).mp hy
  exact (lift_mem E _ _).mpr (h _ hi _ hj)

theorem unlift_entry {σ ρ p}
    (h : E.extension.atPair (E.includeGround σ) ρ (E.includeGround p)) :
    ∃ s, E.includeGround s = ρ ∧ E.ground.atPair σ s p := by
  obtain ⟨D,hd,hσ⟩ := transitive_hull (M := E.ground) σ
  have hr := child (lift_trans E hd) ((lift_mem E _ _).mpr hσ) h
  obtain ⟨s,_,rfl⟩ := (E.membership _ _).mp hr
  exact ⟨s,rfl,(lift_entry E _ _ _).mp h⟩

structure Eval (d v : E.extension.obj) : Prop where
  trans : E.extension.isTrans d
  graph : ∃ r, E.extension.Map v d r
  rule : ∀ σ, E.extension.mem σ d → ∀ y, E.extension.mem y (E.extension.app v σ) ↔
    ∃ ρ p, E.extension.mem ρ d ∧ E.extension.mem p E.generic ∧
      E.extension.atPair σ ρ p ∧ E.extension.app v ρ = y

def ValAt (v : E.extension.obj) (σ : E.ground.obj) := E.extension.app v (E.includeGround σ)
def Active (d : E.extension.obj) (σ : E.ground.obj) := E.extension.mem (E.includeGround σ) d

variable {E} {d v : E.extension.obj} {σ ρ p : E.ground.obj}

theorem Eval.active (H : Eval E d v) (h : Active E d σ) (he : E.ground.atPair σ ρ p) :
    Active E d ρ := child H.trans h ((lift_entry E _ _ _).mpr he)

theorem Eval.members (H : Eval E d v) (h : Active E d σ) (y : E.extension.obj) :
    E.extension.mem y (ValAt E v σ) ↔
    ∃ ρ p, InG E p ∧ E.ground.atPair σ ρ p ∧ ValAt E v ρ = y := by
  rw [ValAt, H.rule _ h]
  constructor
  · rintro ⟨a,b,_,hb,ha,hy⟩
    obtain ⟨p,_,rfl⟩ := E.conditions b hb
    obtain ⟨ρ,rfl,hρ⟩ := unlift_entry E ha
    exact ⟨ρ,p,hb,hρ,hy⟩
  · rintro ⟨ρ,p,hp,hρ,hy⟩
    exact ⟨_,_,H.active h hρ,hp,(lift_entry E _ _ _).mpr hρ,hy⟩

theorem Eval.graph_eq (H : Eval E d v) (h : Active E d σ) (y : E.extension.obj) :
    E.extension.atPair v (E.includeGround σ) y ↔ ValAt E v σ = y := by
  obtain ⟨r,hr⟩ := H.graph
  constructor
  · intro hy
    obtain ⟨z,_,he⟩ := hr.1 _ hy
    obtain ⟨eq,ey⟩ := ordered_inj (M := E.extension) he
    subst z
    exact ey.symm
  · rintro rfl
    exact (hr.2 _ h).2

def Agrees (M : ZFCModel.{u}) (G T v σ x : M.obj) : Prop :=
  M.atPair v σ x ↔ ∃ p, M.mem p G ∧ Cell M T σ x p

def Comparison (E : CohenExtension.{u}) (T : E.ground.obj) (v : E.extension.obj)
    (σ x : E.ground.obj) : Prop :=
  ValAt E v σ = E.includeGround x ↔ ∃ p, InG E p ∧ Cell E.ground T σ x p

theorem Eval.agreement (H : Eval E d v) (h : Active E d σ) (T x : E.ground.obj) :
    Agrees E.extension E.generic (E.includeGround T) v (E.includeGround σ) (E.includeGround x) ↔
      Comparison E T v σ x := by
  rw [Agrees, H.graph_eq h, Comparison]
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨q,hq,hc⟩
    obtain ⟨p,_,rfl⟩ := E.conditions q hq
    exact ⟨p,hq,(lift_cell E _ _ _ _).mp hc⟩
  · rintro ⟨p,hp,hc⟩
    exact ⟨_,hp,(lift_cell E _ _ _ _).mpr hc⟩

end IU16410.NameProof
