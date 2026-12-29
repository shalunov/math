import G53Rigid
import BorelProof.Exhaustion

/-! The active subtree depends on the given action, including its stabilizers. -/
noncomputable section
namespace G53
open Set Weiss

universe u
variable {X : Type u} [MulAction Γ X]

def orbitAt (x : X) (v : Node) := (fun g : Γ => g • x) '' {g | Rigid v g}
def active (x : X) (v : Node) := ¬ (orbitAt x v).Finite
def paths (x : X) : Set Ray := {r | ∀ n, active x (pref r n)}
def P (x : X) : Set Sing := {p | p.val ∈ paths x}

theorem active_down (x : X) {v w : Node} (e : v <+: w) :
    active x w → active x v := by
  intro hw hv
  exact hw (hv.subset (image_mono fun _ t => rigid_down e t))

theorem orbitAt_image (g : Γ) (x : X) (v : Node) :
    (fun y => g • y) '' orbitAt x v ⊆ orbitAt (g • x) (run g v) := by
  rintro _ ⟨_,⟨h,hh,rfl⟩,rfl⟩
  exact ⟨_,rigid_conj g hh,by simp only [mul_smul,inv_smul_smul]⟩

theorem active_move (g : Γ) (x : X) (v : Node) :
    active (g • x) (run g v) ↔ active x v := by
  have aux (h : Γ) (y : X) (u : Node) : active y u → active (h • y) (run h u) := by
    intro a f
    exact a ((f.subset (orbitAt_image h y u)).of_finite_image
      (fun _ _ _ _ e => by simpa using congrArg (fun z => h⁻¹ • z) e))
  exact ⟨fun a => by simpa using aux g⁻¹ _ _ a,aux g x v⟩

theorem paths_closed (x : X) : IsClosed (paths x) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro r hr
  obtain ⟨n,t⟩ := not_forall.mp (show ¬ ∀ n, active x (pref r n) from hr)
  refine ⟨_,?_,pref_open r n,rfl⟩
  intro y e h
  exact t (by rw [show pref r n = pref y n from e]; exact h n)

theorem paths_move (g : Γ) (x : X) (r : Ray) :
    move g r ∈ paths (g • x) ↔ r ∈ paths x := by
  exact forall_congr' (fun n => by rw [pref_move,active_move])

theorem P_move (g : Γ) (x : X) (p : Sing) : shift g p ∈ P (g • x) ↔ p ∈ P x :=
  paths_move g x p.val

theorem finite_orbit_iff (x : X) (v : Node) : (orbitAt x v).Finite ↔
    ∃ s : Finset Γ, ∀ g, Rigid v g → ∃ h ∈ s, g • x = h • x := by
  classical
  constructor
  · intro h
    let := h.to_subtype
    have mem (y : orbitAt x v) : ∃ g : Γ, g • x = y.val := by
      obtain ⟨g,_,e⟩ := y.property
      exact ⟨g,e⟩
    choose f hf using mem
    refine ⟨(finite_range f).toFinset,?_⟩
    intro g hg
    let y : orbitAt x v := ⟨g • x,g,hg,rfl⟩
    exact ⟨f y,by simp,(hf y).symm⟩
  · rintro ⟨s,t⟩
    apply (s.finite_toSet.image (fun h => h • x)).subset
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨h,hs,e⟩ := t g hg
    exact ⟨h,hs,e.symm⟩

variable [MeasurableSpace X] [StandardBorelSpace X]

theorem active_borel (act : BorelAction Γ X) (v : Node) :
    Borel (fun x : X => active x v) := by
  apply Borel.not
  refine Borel.congr ?_ (fun x => (finite_orbit_iff x v).symm)
  exact borel_ex fun s => borel_all fun g => (borel_const _).imp
    (borel_ex fun h => (borel_const _).and (borel_equal.pull (act g) (act h)))

theorem P_borel (act : BorelAction Γ X) (p : Sing) : MeasurableSet {x : X | p ∈ P x} :=
  borel_all fun n => active_borel act (pref p.val n)

end G53
