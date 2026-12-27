import RowDichotomy1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {T U P W B n q r b D i : M.obj} {s : ScalarSystem M} {o : Curve s} {c : AxisField s}

variable {G : GroupCode M} {τ d t z : M.obj}

theorem diff_at_id (G : GroupCode M) {x} (h : M.mem x G.carrier) :
    difference G G.id x = x := by
  have e : G.inverse G.id = G.id :=
    (G.unit_law _ (inverse_mem G G.unit_mem)).2.symm.trans (G.inv_law _ G.unit_mem).1
  rw [difference,e]
  exact (G.unit_law _ h).1

theorem small_positive (s : ScalarSystem M) (r : Radius M) :
    ∃ x : MagnitudeCut s, x ≠ 0 ∧ M.mem (frac r) x.obj := by
  obtain ⟨a,k⟩ := smaller_radius r
  obtain ⟨x,p⟩ := Principal.intro s a
  refine ⟨x,?_,(p _).mpr k⟩
  intro e
  have h := s.coeff.add.1.has a
  rw [show s.Q = x.obj from (congrArg MagnitudeCut.obj e).symm] at h
  exact ((p a).mp h).2 (radius_self _)

theorem banach_pattern (l : Blocks M T U P W) (un : BlocksOf M T U W B)
    (h : InternalRows c o W B G τ d) (sw : M.AtMost W M.K) (size : M.AtMost G.carrier M.K)
    (loc : LocalNorm G s.Q s.R s.f d t z) : Pattern G t T U := by
  obtain ⟨N,J,g⟩ := count_graph s
  obtain ⟨A,r,ea,large⟩ := loc.refine G G.unit_mem (unitRadius M)
  refine ⟨A,r,ea,?_⟩
  intro V hv ev
  obtain ⟨radius,small⟩ := loc.basis G hv ev
  obtain ⟨x,nx,hit⟩ := small_positive s radius
  obtain ⟨n,hn,hn',a,_,scale,gap⟩ := row_scale g o x nx
  obtain ⟨F,p⟩ := row_axes h sw size a
  obtain ⟨X,m,w⟩ := vector_table p l hn
  refine ⟨n,P,X,hn,hn',l.probes,m,?_⟩
  intro y b u k hk
  obtain ⟨v,z',mv,e,q,j⟩ := w y b u k hk
  have hz := word_mem e
  obtain ⟨f,fm,len⟩ := h.rows.read hz
  obtain ⟨i,im⟩ := site_row l hn hk u
  have vals := uniform_coordinates l hn u im fm j
  refine ⟨v,z',mv,e,q,?_,?_⟩
  · intro bit
    apply small _ hz
    rw [diff_at_id G hz]
    exact marked_bound g hn im.1.1 im.1.2 vals (marked_thin l un hn u bit fm j) len gap _ hit
  intro outer
  apply byContradiction
  intro no
  obtain ⟨D,fin,hd,sub⟩ := unmarked_range l un hn hk u no im
  have ge := unmarked_bound g hn im.1.1 im.1.2 vals fin hd sub len scale
  have close := large _ outer
  rw [diff_at_id G hz] at close
  exact (((Principal.one s) _).mp (ge _ close)).2 (radius_self _)

end IU1796.Lower
