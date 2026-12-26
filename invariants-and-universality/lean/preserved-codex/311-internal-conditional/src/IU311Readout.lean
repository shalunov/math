import IU311Together
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

def Enumerates (M : Model.{u}) (d layout n t x : M.obj) :=
  ArrayOn M d x ∧ Injects M d x ∧
    (∀ i, M.mem i d → Col M n t (read M x i) (read M layout i)) ∧
    ∀ r, Seen M n t r → ∃ i, M.mem i d ∧ read M x i = r

variable {n t t' d layout x y H L e l w q k b z I ar ops j : M.obj}

theorem presented_exact (h : Enumerates M d layout n t x) (ht : On M n t) :
    presented M n d layout x = t := by
  have on : On M n (presented M n d layout x) :=
    (tab_spec _ (f:=gather M d layout x)
      (vGather (V.const _) (V.const _) (V.const _) (V.root M))).1
  apply On.ext on ht
  intro i hi
  apply M.ext
  intro r
  rw [presentation_spec h.1 hi]
  constructor
  · rintro ⟨a,ha,hc,rfl⟩
    exact ((h.2.2.1 a ha i).mp hc).2
  · intro hr
    obtain ⟨a,ha,rfl⟩ := h.2.2.2 _ ⟨i,hi,hr⟩
    exact ⟨a,ha,(h.2.2.1 _ ha _).mpr ⟨hi,hr⟩,rfl⟩

theorem observed_on (h : Enumerates M d layout n t x) (ht : Input M n t) (H : M.obj) :
    observed M n H d layout x = read M H t := by
  rw [observed,presented_exact h ht.1,ite_eq_left ht]

/-- The two completions are arbitrary individual boards with the right
ranges. A single common readout test applies to both presentations. -/
theorem same_readout {G : M.obj}
    (h : Enumerates M d layout n t x) (ht : Input M n t)
    (h' : Enumerates M d layout n t' y) (ht' : Input M n t')
    (good : ∀ r s, ArrayOn M d r → ArrayOn M d s → Pass M G r → Pass M G s →
      observed M n H d layout r = observed M n H d layout s)
    (hx : Pass M G x) (hy : Pass M G y) : read M H t = read M H t' := by
  rw [← observed_on h ht,← observed_on h' ht']
  exact good _ _ h.1 h'.1 hx hy

theorem marked_readout (h : Enumerates M d layout n t x) (ht : Input M n t)
    (hl : ∀ r, ArrayOn M d r → read M L r = observed M n H d layout r)
    (pass : ¬ M.mem x (Misses M d L)) :
    M.mem w (read M H t) ↔ ∃ u, Small M u ∧ M.sub u x ∧ M.mem w (Labels M d u L) := by
  rw [← observed_on h ht,← hl _ h.1]
  apply Classical.byContradiction
  intro no
  apply pass
  rw [Misses,mem_cut _ (by cross311)]
  exact ⟨(mem_boards _ _).mpr h.1,fun all => no (all w)⟩

theorem avoid_readout (h : Enumerates M d layout n t x) (ht : Input M n t)
    (hl : ∀ r, ArrayOn M d r → read M L r = observed M n H d layout r)
    (hb : ArrayOn M q b) (eq : fixSlots M d b = x) (ek : read M b k = z)
    (pass : ¬ M.mem b (BadHit M q d k L)) :
    ¬ M.mem z (read M H t) := by
  rw [← observed_on h ht,← hl _ h.1]
  intro hw
  apply pass
  rw [BadHit,mem_cut _ (by cross311),eq,ek]
  exact ⟨(mem_boards _ _).mpr hb,hw⟩

theorem raw_observed {P K : M.obj} (hp : Raw M P K)
    (ht : Vector M n t) (it : Injects M n t)
    (h : Enumerates M d layout n (act M (build M (rawBank M P)) n t) x) (H : M.obj) :
    observed M n H d layout x = read M H (act M (build M (rawBank M P)) n t) :=
  observed_on h (act_input (from_raw hp) ht it) H

/-- The requested consumer type, recorded without an inhabitant. -/
def OrdinalOnly.{v} := ∀ M : Model.{v}, AD M → Ordinal311 M

/-- The full owner type, recorded without an inhabitant. -/
def InternalOwner.{v} := ∀ M : Model.{v}, AD M → Printed311AD M

theorem consumer_projection (h : InternalOwner.{u}) : OrdinalOnly.{u} :=
  ordinal_projection h

end IU311Internal
