import NormInclusions1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D G : GroupCode M) {Q R f g w P a Z τ σ d j : M.obj}

theorem axis_scale (r : Records M Q R f g w P a Z) (s : Restricted D M.K Z)
    (l : ScalesRecords D R Z τ) (h : M.mem (recordAt G σ d) Z)
    (k : Axis D G Z (M.ordered σ d) j) {u x} (hu : M.mem u R) (hx : M.mem x G.carrier) :
    M.app j (joinVal M σ u x) = joinVal M τ u (M.app j x) := by
  have n := ((r.read G).mp h).2.1
  have y := n.action.mem G hu hx
  have m := k.embedding.1.1
  have z := (m.2 _ hx).1
  apply r.same_values D s (m.2 _ y).1 (l.1.mem D hu z)
  intro J ρ b v t
  rw [l.2 _ _ hu z _ _ _ v]
  by_cases e : recordAt J ρ b = recordAt G σ d
  · obtain ⟨rfl,i⟩ := same_diagram J e
    obtain ⟨rfl,rfl⟩ := ordered_inj i
    unfold recordAt
    rw [k.here _ y,k.here _ hx]
  · unfold recordAt
    rw [k.away _ y _ _ v e,k.away _ hx _ _ v e,t.scale_unit J hu]

/-- This describes the row in the actual finite-support sum, before
    a summation formula for its norm has been supplied. -/
def DirectCopy (Z R σ d τ : M.obj) :=
  ∃ (J : GroupCode M) (ρ b i h k : M.obj),
    M.mem (recordAt J ρ b) Z ∧ Copy G J i ∧ LinearCopy G J R σ ρ d b i ∧
    Axis D J Z (M.ordered ρ b) h ∧ (∀ x, M.mem x G.carrier → M.app k x = M.app h (M.app i x)) ∧
    Embedding G D k ∧ ∀ u x, M.mem u R → M.mem x G.carrier →
      M.app k (joinVal M σ u x) = joinVal M τ u (M.app k x)

theorem direct_copy (r : Records M Q R f g w P a Z) (s : Restricted D M.K Z)
    (l : ScalesRecords D R Z τ) (cp : M.CountablePower M.K)
    (ha : M.mem a R) (n : NormSpace G Q R f g w σ d) (v : Definite G Q d)
    (den : DensityLE G d M.K) (law : MidpointLaw G d f P σ a) :
    DirectCopy D G Z R σ d τ := by
  obtain ⟨J,ρ,b,i,o,c,y⟩ := r.accept G cp ha n v den law
  obtain ⟨h,k⟩ := norm_axis D J r s o
  have m := k.embedding.1
  obtain ⟨u,t,e⟩ := post c.map m.1
  refine ⟨J,ρ,b,i,h,u,o,c,y,k,e,⟨⟨t,?_,?_⟩,?_⟩,?_⟩
  · rw [e _ G.unit_mem,c.unit,m.2.1]
  · intro x z hx hz
    rw [e _ (product_mem G hx hz),c.prod _ _ hx hz,e _ hx,e _ hz,
      m.2.2 _ _ (c.map.2 _ hx).1 (c.map.2 _ hz).1]
  · intro x z hx hz a'
    rw [e _ hx,e _ hz] at a'
    exact c.inj _ _ hx hz (k.embedding.2 _ _ (c.map.2 _ hx).1 (c.map.2 _ hz).1 a')
  · intro α x ha' hx
    rw [e _ (n.action.mem G ha' hx),e _ hx,y.scalar _ _ ha' hx,
      axis_scale D J r s l o k ha' (c.map.2 _ hx).1]

end IU1796.History
