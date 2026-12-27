import NormDirectLaws1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (D G : GroupCode M) {Q R f g w P a Z τ σ d i : M.obj}

theorem Records.spike (r : Records M Q R f g w P a Z) (s : Restricted D M.K Z)
    (_h : M.mem (diagram G i) Z) {x} (hx : M.mem x G.carrier) :
    ∃ y, M.mem y D.carrier ∧ Spike M (diagram G i) x y := by
  obtain ⟨_,c⟩ := M.relate Z M.K (push (diagram G i) (M.env x))
    (fun t => (t 0 = t 2 → t 1 = t 3) ∧ (t 0 ≠ t 2 → Default M (t 0) (t 1)))
    (by unfold Default Components; sets16410)
  change M.Rel Z M.K _ (fun u v => (u = diagram G i → v = x) ∧ (u ≠ diagram G i → Default M u v)) at c
  apply r.assemble s.sections c (finite_insert (U := diagram G i) (empty_finite M))
  intro J b z
  by_cases k : diagram J b = diagram G i
  · obtain ⟨rfl,rfl⟩ := same_diagram J k
    exact ⟨x,hx,fun no => (no ((M.adjoin_iff _ _ _).mpr (.inr rfl))).elim,
      fun _ => rfl,fun u => (u rfl).elim⟩
  exact ⟨J.id,J.unit_mem,fun _ => rfl,fun l => (k l).elim,fun _ => (default_iff J).mpr rfl⟩

theorem norm_axis (r : Records M Q R f g w P a Z) (s : Restricted D M.K Z)
    (h : M.mem (diagram G i) Z) : ∃ j, Axis D G Z i j := by
  obtain ⟨_,c⟩ := M.relate G.carrier D.carrier (M.env (diagram G i))
    (fun u => Spike M (u 2) (u 0) (u 1)) (by unfold Spike Default Components; sets16410)
  obtain ⟨j,m,t⟩ := ZFCModel.select c (fun _ => r.spike D G s h)
  have val {x} (hx : M.mem x G.carrier) := (m.2 _ hx).1
  have ev {x} (hx : M.mem x G.carrier) {z} (hz : M.mem z Z) :=
    t _ hx _ _ ((((s.sections _).mp (val hx)).1.2 _ hz).2)
  have here (x) (hx : M.mem x G.carrier) : M.app (M.app j x) (diagram G i) = x :=
    (ev hx h).1 rfl
  have away (x) (hx : M.mem x G.carrier) (J : GroupCode M) b (z : M.mem (diagram J b) Z)
      (ne : diagram J b ≠ diagram G i) : M.app (M.app j x) (diagram J b) = J.id :=
    (default_iff J).mp ((ev hx z).2 ne)
  refine ⟨j,⟨⟨m,?_,?_⟩,fun _ _ hx hy e => (here _ hx).symm.trans
    ((congrArg (fun y => M.app y (diagram G i)) e).trans (here _ hy))⟩,here,away⟩
  · apply r.ext s.sections (val G.unit_mem) D.unit_mem
    intro J b z
    rw [s.neutral J b z]
    by_cases ne : diagram J b = diagram G i
    · obtain ⟨rfl,rfl⟩ := same_diagram J ne
      exact here _ J.unit_mem
    · exact away _ G.unit_mem J b z ne
  intro x y hx hy
  have hxy := product_mem G hx hy
  apply r.ext s.sections (val hxy) (product_mem D (val hx) (val hy))
  intro J b z
  rw [s.product _ _ (val hx) (val hy) _ _ z]
  by_cases ne : diagram J b = diagram G i
  · obtain ⟨rfl,rfl⟩ := same_diagram J ne
    rw [here _ hxy,here _ hx,here _ hy]
  · rw [away _ hxy J b z ne,away _ hx J b z ne,away _ hy J b z ne]
    exact (J.unit_law _ J.unit_mem).1.symm

end IU1796.History
