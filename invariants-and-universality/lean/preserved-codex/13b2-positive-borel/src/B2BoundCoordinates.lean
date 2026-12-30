import B2ScanGraph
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

/-- Expanded telescope of a scan with a variable or a constant input.
Only the identity instance is used in the reconstruction below. -/
def coordinateRegister (V : ZFCModel.{0}) (F : V.obj → V.obj) :=
  (∀ r, V.mem (F r) (C V)) ∧ ∀ {Γ : Type} {ρ : Γ → Nat → V.obj} {I : Γ → V.obj},
    ((∃ n, ∀ u, ρ u n = I u) ∨ (∃ c, ∀ u, c = I u)) →
    (∀ u, Event V (fun r => V.mem (I u) (F r))) ∧
    ∃ (k : Nat → Γ → V.obj) (φ : Formula),
      (∀ n, (∃ l, ∀ u, ρ u l = k n u) ∨ ∃ c, ∀ u, c = k n u) ∧
      ∀ u r, φ.holds V.mem (push r (fun i => k i u)) ↔ V.mem (I u) (F r)

theorem coordinateRegister.bound {F₀ : V.obj → V.obj} (h : coordinateRegister V F₀) :
    bitScan V F₀ := by
  obtain ⟨b,k,φ,p,d⟩ := h.2 (Γ := V.obj) (ρ := fun x _ => x) (I := id)
    (.inl ⟨0,fun _ => rfl⟩)
  refine ⟨h.1,b,k,φ,fun n => ?_,d⟩
  exact (p n).imp (fun ⟨_,e⟩ => e) id

def registerProjection (V : ZFCModel.{0}) (P : V.obj → V.obj → Prop) :=
  ∃ h : V.obj → V.obj → V.obj → V.obj → Prop,
    (∀ X Y Z W, coordinateRegister V X → coordinateRegister V Y →
      coordinateRegister V Z → coordinateRegister V W →
      Event V (fun r => h (X r) (Y r) (Z r) (W r))) ∧
    ∀ x y, V.mem x (C V) → V.mem y (C V) →
      (P x y ↔ ∃ z, V.mem z (C V) ∧ ∀ w, V.mem w (C V) → h x y z w)

theorem fourMatrix.onRegisters {P : V.obj → V.obj → Prop} (p : fourMatrix V P) :
    registerProjection V P := by
  obtain ⟨h,b,r⟩ := p
  refine ⟨h,?_,r⟩
  intro X Y Z W a c d e
  obtain ⟨f,fm,m⟩ := a.bound.graph
  obtain ⟨g,gm,n⟩ := c.bound.graph
  obtain ⟨u,um,i⟩ := d.bound.graph
  obtain ⟨v,vm,j⟩ := e.bound.graph
  exact (b f g u v fm gm um vm).agree fun x t => by rw [m _ t,n _ t,i _ t,j _ t]

end IU13B2.Dyadic.InternalTree.Loom
