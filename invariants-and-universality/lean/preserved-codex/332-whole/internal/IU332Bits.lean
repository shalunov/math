import IU332Families
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

variable {Y h g a r : M.obj} {n i : N M}

/-- The entire component, with no use of a standardness assumption. -/
theorem reach_rows (p : Induced M Y h g a) (hi : i < width r n) (w : M.obj) :
    Reach M h (rows M Y a r) (vertex a n i) w ↔
      ∃ j : N M, j < width r n ∧ vertex a n j = w := by
  constructor
  · rintro ⟨_,hw⟩
    obtain ⟨C,mc⟩ := sep (rows M Y a r)
      (p:=fun x => ∃ j : N M, j < width r n ∧ vertex a n j = x) (by rowfo)
    refine ((mc w).mp (hw C ((mc _).mpr ⟨hit p hi,i,hi,rfl⟩) ?_)).2
    intro x y _ hy xc e
    obtain ⟨_,j,_,rfl⟩ := (mc _).mp xc
    obtain ⟨m,k,ok,rfl⟩ := (memRows p _ _).mp hy
    obtain ⟨rfl,_⟩ := (vert_edge p).mp e
    exact (mc _).mpr ⟨hy,k,ok,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    refine ⟨hit p hj,fun A ha closed => ?_⟩
    by_cases d : i = j
    · exact d ▸ ha
    exact closed _ _ (hit p hi) (hit p hj) ha ((vert_edge p).mpr ⟨rfl,d⟩)

theorem component_size (p : Induced M Y h g a) (hi : i < width r n) :
    Size M (Reach M h (rows M Y a r) (vertex a n i)) (width r n) := by
  obtain ⟨f,on,eq⟩ := map_exists (width r n).v (f:=fun z => vertex a n (asN M z))
    (by rowfo)
  have norm (x) (hx : M.mem x (width r n).v) : (asN M x).v = x :=
    congrArg N.v (asN_v (⟨x,bounded_nat _ _ hx⟩ : N M))
  refine ⟨f,on,?_,fun x => (reach_rows p hi x).trans ⟨?_,?_⟩⟩
  · intro x y hx hy e
    rw [eq x hx,eq y hy] at e
    exact (norm _ hx).symm.trans ((congrArg N.v (vert_inj p e).2).trans (norm _ hy))
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.v,hj,by rw [eq j.v hj,asN_v]⟩
  · rintro ⟨j,hj,rfl⟩
    rw [eq _ hj]
    refine ⟨asN M j,?_,rfl⟩
    change M.mem (asN M j).v _
    rwa [norm _ hj]

theorem read_bit (p : Induced M Y h g a) (r : M.obj) (n : N M) :
    bit M h (rows M Y a r) n ↔ M.mem n.v r := by
  constructor
  · rintro ⟨x,hx,k⟩
    obtain ⟨m,i,ok,rfl⟩ := (memRows p _ _).mp hx
    exact ((width_eq r).mp (size_unique (component_size p ok) k)).2
  · intro b
    have pos := width_pos r n
    have w := component_size p pos
    rw [(width_eq r).mpr ⟨rfl,b⟩] at w
    exact ⟨_,hit p pos,w⟩

theorem realize (p : Induced M Y h g a) (hr : M.mem r (Cantor M)) :
    color M h (rows M Y a r) = r := by
  apply M.ext
  intro x
  rw [color_spec,read_bit p]
  have norm (hx : M.mem x M.omega) : (asN M x).v = x :=
    congrArg N.v (asN_v (⟨x,hx⟩ : N M))
  constructor
  · rintro ⟨hx,h⟩
    rwa [norm hx] at h
  · intro hx
    have ok := (M.power_spec _ _).mp hr _ hx
    exact ⟨ok,by rwa [norm ok]⟩

end IU332AD
