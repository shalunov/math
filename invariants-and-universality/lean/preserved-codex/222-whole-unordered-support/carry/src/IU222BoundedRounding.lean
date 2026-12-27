import IU222PairedPosterior
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {R T V W : Fn M} {a : N M}

def Under (R T : Fn M) := ∃ c, ∀ k, R k ≤ plus (T k) c
def SameCost (R T : Fn M) := Under R T ∧ Under T R
def addCost (R T : Fn M) : Fn M := fun k => plus (R k) (T k)
def timesCost (a : N M) (R : Fn M) : Fn M := fun k => weighted a (R k)

theorem exact_under (h : ∀ k, R k ≤ T k) : Under R T :=
  ⟨0,fun k => by rw [p0]; exact h k⟩

theorem exact_cost (h : ∀ k, R k = T k) : SameCost R T :=
  ⟨exact_under fun k => .inl (h k),exact_under fun k => .inl (h k).symm⟩

theorem under_refl (R : Fn M) : Under R R := exact_under fun _ => refl _
theorem same_refl (R : Fn M) : SameCost R R := exact_cost fun _ => rfl

theorem Under.trans (h : Under R T) (v : Under T V) : Under R V := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,v⟩ := v
  exact ⟨plus b a,fun k => by rw [← add_assoc]; exact ll (h k) (monoL _ (v k))⟩

theorem Under.add (h : Under R T) (v : Under V W) : Under (addCost R V) (addCost T W) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,v⟩ := v
  exact ⟨plus a b,fun k => by unfold addCost; rw [add_swap]; exact sum_mono (h k) (v k)⟩

theorem Under.scale (h : Under R T) (a : N M) :
    Under (timesCost a R) (timesCost a T) := by
  obtain ⟨b,h⟩ := h
  exact ⟨weighted a b,fun k => by unfold timesCost; rw [← wt_add]; exact wt_monoR _ (h k)⟩

theorem Under.cancel (h : Under (addCost R T) (addCost R V)) : Under T V := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,fun k => (total _ _).resolve_right fun l => ?_⟩
  have v := h k
  rw [addCost,addCost,add_assoc] at v
  exact nlt v (strictR _ l)

theorem SameCost.symm (h : SameCost R T) : SameCost T R := ⟨h.2,h.1⟩

theorem SameCost.trans (h : SameCost R T) (v : SameCost T V) : SameCost R V :=
  ⟨h.1.trans v.1,v.2.trans h.2⟩

theorem SameCost.add (h : SameCost R T) (v : SameCost V W) :
    SameCost (addCost R V) (addCost T W) := ⟨h.1.add v.1,h.2.add v.2⟩

theorem SameCost.scale (h : SameCost R T) (a : N M) :
    SameCost (timesCost a R) (timesCost a T) := ⟨h.1.scale a,h.2.scale a⟩

theorem adjacent_cost (h : Adjacent R T) : SameCost R T := by
  have e (i : N M) : plus i 1 = S i := by rw [show (1:N M) = S 0 from rfl,ps,p0]
  exact ⟨⟨1,fun k => by rw [e]; exact (h k).1⟩,⟨1,fun k => by rw [e]; exact (h k).2⟩⟩

theorem mass_under {P Q : Real M → Prop} {b : N M} (h : MassLE P Q a b) :
    Under (timesCost a (units P)) (timesCost b (units Q)) := by
  exact ⟨b,fun k => by simpa only [timesCost,weighted_s] using massLE_def.mp h k⟩

end IU222FO.Decode
