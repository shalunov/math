import IU311Least
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

variable {u v d e x y q p a b : M.obj}

def Numbered (M : Model.{u}) (q p s : M.obj) :=
  Small M q ∧ M.sub q M.omega ∧ ArrayOn M q p ∧ Injects M q p ∧
    ∀ z, M.mem z s ↔ ∃ i, M.mem i q ∧ read M p i = z

theorem numbered {s : M.obj} (hs : Win M s) :
    ∃ q p, Numbered M q p s := by
  obtain ⟨n,f,_,fi,fn'⟩ := hs.1
  obtain ⟨q,hq⟩ := IU823FO.replace s (f:=read M f) (by obj311)
  obtain ⟨p,hp,he⟩ := map_exists q
    (f:=fun i => pick M.empty fun z => M.mem z s ∧ read M f z = i)
    (by apply V.pick <;> obj311)
  have qi (z) (hz : M.mem z s) := (hq _).mpr ⟨z,hz,rfl⟩
  have inv (z) (hz : M.mem z s) : read M p (read M f z) = z := by
    rw [he _ (qi _ hz)]
    exact pick_spec ⟨hz,rfl⟩ fun _ h => fi _ _ h.1 hz h.2
  have sub : M.sub q n.v := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := (hq _).mp hi
    exact fn' _ hz
  refine ⟨q,p,(small_nat _).subset sub,fun i hi => bounded_nat n _ (sub _ hi),
    ⟨hp,fun i hi => ?_⟩,fun i j hi hj eq => ?_,fun z => ?_⟩
  · obtain ⟨z,hz,rfl⟩ := (hq _).mp hi
    rw [inv _ hz]
    exact hs.2 _ hz
  · obtain ⟨z,hz,rfl⟩ := (hq _).mp hi
    obtain ⟨r,hr,rfl⟩ := (hq _).mp hj
    rw [inv _ hz,inv _ hr] at eq
    rw [eq]
  · refine ⟨fun hz => ⟨_,qi _ hz,inv _ hz⟩,?_⟩
    rintro ⟨i,hi,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (hq _).mp hi
    rwa [inv _ hz]

theorem recode {s : M.obj} (h : Numbered M q p s) (hx : ArrayOn M d x)
    (hin : Injects M d x) (hu : M.sub u x) (hs : M.sub (Values M u) s) :
    ∃ a f, Locations M q a d f ∧ place M d a f p = u ∧
      ∀ i, M.mem i a ↔ M.mem i q ∧ M.mem (read M p i) (Values M u) := by
  obtain ⟨a,ha⟩ := sep q (p:=fun i => M.mem (read M p i) (Values M u)) (by obj311)
  obtain ⟨f,hf,he⟩ := map_exists a
    (f:=fun i => pick M.empty (fun j => M.atPair u j (read M p i)))
    (by unfold Sets.atPair; apply V.pick <;> obj311)
  have slot (j z) (hj : M.atPair u j z) : M.mem j d ∧ read M x j = z := by
    obtain ⟨i,hi,eq⟩ := (hx.1 _).mp (hu _ hj)
    exact ⟨(op_inj eq).1.symm ▸ hi,read_on hx.1 (hu _ hj)⟩
  have inv (i j) (hi : M.mem i a) (hj : M.atPair u j (read M p i)) : read M f i = j := by
    rw [he _ hi]
    exact pick_spec hj fun l hl => hin _ _ (slot _ _ hl).1 (slot _ _ hj).1
      ((slot _ _ hl).2.trans (slot _ _ hj).2.symm)
  have ok (i) (hi : M.mem i a) : M.atPair u (read M f i) (read M p i) := by
    obtain ⟨j,hj⟩ := ((mem_values _ _).mp ((ha _).mp hi).2).2
    rwa [inv i j hi hj]
  have aq : M.sub a q := fun i hi => ((ha i).mp hi).1
  have loc : Locations M q a d f := by
    refine ⟨h.1.subset aq,aq,hf,fun i j hi hj e => ?_,fun _ hi => (slot _ _ (ok _ hi)).1⟩
    apply h.2.2.2.1 _ _ (aq _ hi) (aq _ hj)
    rw [← (slot _ _ (ok _ hi)).2,← (slot _ _ (ok _ hj)).2,e]
  refine ⟨_,_,loc,?_,ha⟩
  apply M.ext
  intro z
  rw [place_iff loc h.2.2.1]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ok _ hi
  · intro hz
    obtain ⟨j,hj,rfl⟩ := (hx.1 _).mp (hu _ hz)
    have hv := (mem_values _ _).mpr ⟨hx.2 _ hj,j,hz⟩
    obtain ⟨i,hi,eq⟩ := (h.2.2.2.2 _).mp (hs _ hv)
    have hm := (ha i).mpr ⟨hi,by rwa [eq]⟩
    have ei := inv i j hm (by rwa [eq])
    exact ⟨_,hm,by rw [ei,eq]⟩

theorem joint_marks (hx : ArrayOn M d x) (ix : Injects M d x) (hu : Small M u) (ux : M.sub u x)
    (hy : ArrayOn M e y) (iy : Injects M e y) (hv : Small M v) (vy : M.sub v y) :
    ∃ q p a b c f g, Numbered M q p (plusSet M (Values M u) (Values M v)) ∧
      Locations M q a d f ∧ Locations M q b e g ∧
      place M d a f p = u ∧ place M e b g p = v ∧
      (∀ i, M.mem i c ↔ M.mem i a ∧ M.mem i b) ∧
      (∀ i, M.mem i q ↔ M.mem i a ∨ M.mem i b) := by
  have h1 := values_small hx hu ux
  have h2 := values_small hy hv vy
  obtain ⟨q,p,hp⟩ := numbered (M:=M) ⟨h1.1.union h2.1,fun z hz =>
    ((plus_mem _ _ _ _).mp hz).elim (h1.2 z) (h2.2 z)⟩
  obtain ⟨a,f,ha,ea,ka⟩ := recode hp hx ix ux (fun _ hz => (plus_mem _ _ _ _).mpr (.inl hz))
  obtain ⟨b,g,hb,eb,kb⟩ := recode hp hy iy vy (fun _ hz => (plus_mem _ _ _ _).mpr (.inr hz))
  obtain ⟨c,hc⟩ := sep a (p:=fun i => M.mem i b) (by obj311)
  refine ⟨q,p,a,b,c,f,g,hp,ha,hb,ea,eb,hc,fun i => ⟨fun hi => ?_,
    fun h => h.elim (ha.2.1 i) (hb.2.1 i)⟩⟩
  have h := (hp.2.2.2.2 _).mpr ⟨i,hi,rfl⟩
  exact ((plus_mem _ _ _ _).mp h).elim (fun e => .inl ((ka _).mpr ⟨hi,e⟩))
    (fun e => .inr ((kb _).mpr ⟨hi,e⟩))

end IU311Internal
