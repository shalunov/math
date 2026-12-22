module
public import ECCountVisibleOrdinary16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Toric16.General16 Return14 Tropical
variable {n d e m:ℕ}
theorem intrinsic_control {W:Set (Point (d+2))} (M:Model W d) (N:Space (d+2)→L[ℝ]Space d)
    (live:(interior (N '' Trop W)).Nonempty):
    ∃C:ℝ,0<C ∧ ∃R:Set (Space (d+2)),0∈R ∧ R⊆Trop W ∧ controlled N C R:=by
  classical
  cases d with
  | zero=>
    refine ⟨1,one_pos,{0},rfl,fun x h=>?_,?_⟩
    · exact (show x=0 from h) ▸ zero_trop M.irred.1 M.closed.1
    · intro x hx v; obtain rfl: x=0 := hx
      refine ⟨0,rfl,?_,?_⟩
      · apply Subsingleton.elim
      simp
  | succ d=>
    obtain ⟨L⟩:=Newton16.actual_layout M
    obtain ⟨C⟩:=Newton16.common_catalogue L
    have dim:=C.pure_bank
    obtain ⟨b,bp,bd,_⟩:=optimal_bound C.bank N dim
    refine ⟨b,lt_of_lt_of_le zero_lt_one bp,retained C.bank N,C.visible_zero M 0 N live,?_,fun x hx v=>EAC.Tropical.displacement C.bank N dim (C.balanced_bank M 0) bd hx v⟩
    rintro x ⟨i,_,xo⟩;exact C.bank_inside M 0 i xo

theorem initial_control {V:HExp (e+1) ((d+2)+1) m} {c:Vec m} (livepoly:∃h,HEval V c h≠0)
    (N:Space (d+2)→L[ℝ]Space d) (up:e≤d) (live:(interior (N '' Trop (toricSupport V c))).Nonempty):
    ∃C:ℝ,0<C ∧ ∃R:Set (Space (d+2)),0∈R ∧ R⊆Trop (toricSupport V c) ∧ controlled N C R:=by
  obtain ⟨W,sub,M,dom⟩:=visible_initial_component livepoly N up live
  obtain ⟨C,cp,R,zero,ss,a⟩:=intrinsic_control M N dom
  exact ⟨C,cp,R,zero,ss.trans (trop_mono sub),a⟩

theorem local_projection {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x:E} {G T:Set E} (N:E→L[ℝ]F) (v:x∈visibleLocus G N) (loc:∀ᶠy in 𝓝 x,y∈G→y-x∈T):
    (interior (N '' T)).Nonempty:=by
  obtain ⟨ε,ep,sub⟩:=Metric.mem_nhds_iff.mp loc
  let U:=interior (N '' (G∩ball x ε))
  have op:IsOpen ((fun w:F=> -N x + w) '' U):=isOpenMap_add_left _ _ isOpen_interior
  apply ((v ε ep).image (fun w:F=> -N x+w)).mono (interior_maximal ?_ op)
  rintro _ ⟨w,hw,rfl⟩;obtain ⟨y,⟨yg,yb⟩,rfl⟩:=interior_subset hw
  exact ⟨y-x,sub yb yg,by rw [map_sub];abel⟩

/-- A SINGLE uniform inverse normal bound for all ordinary stars of
the genuinely nontrivially valued Chow subdivision.  The finite bank here
consists of the actual leading coefficient masks, not assumed globally
compatible cones or weights. -/
theorem valued_displacement {V:HExp (e+1) ((d+2)+1) m} (inj:Function.Injective V) (c:Vec m) (nz:c≠0)
    (a:Fin m→ℝ) (up:e≤d) (N:Space (d+2)→L[ℝ]Space d)
    (good:∀w,let h:=inCoeff c (fun i=>a i+costDir V w i); h≠0 ∧ incidenceComplete V h):
    ∃C:ℝ,0<C ∧ controlled N C (visibleLocus (valuedSupport V c a) N):=by
  classical
  let mask (I:Finset (Fin m)):Vec m:=fun i=>if i∈I then c i else 0
  let T(I:Finset (Fin m)):=Trop (toricSupport V (mask I))
  let J:={I:Finset (Fin m)//mask I≠0 ∧ (interior (N '' T I)).Nonempty}
  have forMask (j:J):∃C:ℝ,0<C∧∃R:Set (Space (d+2)),0∈R∧ R⊆T j.val ∧ controlled N C R:=
    initial_control (distinct_live inj j.property.1) N up j.property.2
  choose b bp R zero sub reach using forMask
  obtain ⟨B,hb⟩:=(finite_range b).bddAbove
  let C:=max 1 B
  have cp:0<C:=lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨C,cp,full_rich_displacement N _ cp ?_⟩
  intro z rich
  let f:=fun i=>a i+costDir V z i
  let I:=Finset.univ.filter (low c f)
  have eq:inCoeff c f=mask I:=by funext i;simp [inCoeff,mask,I]
  have near:=valued_local_star V inj c nz a z (good z)
  change ∀ᶠy in 𝓝 z,y∈valuedSupport V c a ↔ y-z∈Trop (toricSupport V (inCoeff c f)) at near
  rw [eq] at near
  let j:J:=⟨I,eq ▸ (good z).1,local_projection N rich (near.mono fun _ hh=>hh.mp)⟩
  have le:b j≤C:=(hb (mem_range_self j)).trans (le_max_right ..)
  refine ⟨R j,zero j,fun x hx v=>?_,near.mono fun y co hy=>co.mpr (sub j hy)⟩
  obtain ⟨w,wm,wd,wb⟩:=reach j x hx v
  exact ⟨w,wm,wd,wb.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩
end EAC.ResultI.Phase15
end

