import IU311MarkedCategory

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

variable {d a b f x y z U : M.obj}

theorem empty_mark (M : Model.{u}) (d : M.obj) : Mark M d M.empty :=
  ⟨small_empty M,blank_array d⟩

theorem read_fixed (a p i : M.obj) (hi : M.mem i a) : read M (fixSlots M a p) i = read M p i :=
  (tab_spec _ (f:=read M p) (by obj311)).2 i hi

theorem read_glue_left (h : Split M d a b) (x y i : M.obj) (hi : M.mem i a) :
    read M (glue M d a x y) i = read M x i := by
  rw [(glue_spec _ _ _ _).2 _ (h.left _ hi),ite_eq_left hi]

theorem read_glue_right (h : Split M d a b) (x y i : M.obj) (hi : M.mem i b) :
    read M (glue M d a x y) i = read M y i := by
  rw [(glue_spec _ _ _ _).2 _ (h.right _ hi),ite_eq_right
    (show ¬ M.mem i a from fun l => h.2 i l hi)]

theorem glue_keeps (h : Split M d a b) {x y : M.obj} (hx : ArrayOn M a x) (hy : ArrayOn M b y) :
    Fits M d x (glue M d a x y) := by
  refine ⟨(h.fits hx hy).1,fun z hz => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (hx.1 _).mp hz
  exact ((glue_spec _ _ _ _).1 _).mpr ⟨i,h.left i hi,by rw [read_glue_left h x y i hi]⟩

theorem fixed_glue_left (h : Split M d a b) (hx : ArrayOn M a x) :
    fixSlots M a (glue M d a x y) = x := by
  apply On.ext (tab_spec _ (f:=read M (glue M d a x y)) (by obj311)).1 hx.1
  intro i hi
  change read M (fixSlots M a (glue M d a x y)) i = read M x i
  rw [read_fixed _ _ _ hi,read_glue_left h x y i hi]

theorem reads_mark (h : Fits M d x z) (hx : ArrayOn M a x) (i : M.obj) (hi : M.mem i a) :
    read M z i = read M x i :=
  read_on h.1.1 (h.2 _ ((hx.1 _).mpr ⟨i,hi,rfl⟩))

theorem lift_dense_tail (h : Split M d a b) (hx : ArrayOn M a x)
    (hU : DenseRel M b M.empty (tailSet M d a b x U)) : DenseRel M d x U := by
  intro z hz s hs sd n
  obtain ⟨t,ht,tb,st⟩ := cyl_piece hs b
  have hZ := restrict_array h.right hz.1
  obtain ⟨y,hy,cy,mem⟩ := hU (fixSlots M b z) ⟨hZ,empty_sub _⟩ t ht tb n
  refine ⟨glue M d a x y,glue_keeps h hx hy.1,?_,(tail_iff hy.1 _ _ _ _).mp mem⟩
  intro i hi k hk
  rcases (h.1 _).mp (sd _ hi) with ia | ib
  · rw [read_glue_left h x y i ia,reads_mark hz hx i ia]
  · rw [read_glue_right h x y i ib]
    have e := cy i (st i hi ib) k hk
    rwa [read_fixed _ _ _ ib] at e

theorem dGoodTail {Γ : Type u} {A : Ctx M Γ} {x U : Γ → M.obj} (hx : V A x) (hU : V A U) :
    D A (fun s => OpenRel M b M.empty (tailSet M d a b (x s) (U s)) ∧
      DenseRel M b M.empty (tailSet M d a b (x s) (U s))) :=
  (dOpen (V.const _) (V.const _) (vTail (V.const _) (V.const _) (V.const _) hx hU)).and
    (dDense (V.const _) (V.const _) (vTail (V.const _) (V.const _) (V.const _) hx hU))

/-- Actual generic sections of any residual set on internally numbered
boards, with unchanged marked graph representation. -/
theorem split_residual_sections (ad : AD M) (h : Split M d a b)
    (fi : Injects M d f) (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    {P : M.obj → Prop} (hp : Residual M d M.empty P) :
    Residual M a M.empty (fun x => Residual M d x P) := by
  let ia : Injects M a f := fun i j hi hj he => fi i j (h.left _ hi) (h.left _ hj) he
  let ib : Injects M b f := fun i j hi hj he => fi i j (h.right _ hi) (h.right _ hj) he
  obtain ⟨B,hB⟩ := marked_base (empty_mark M b) ib (fun i hi => toN i (h.right _ hi))
  have o := marked_omegaMeet_of_AD ad (empty_mark M a) ia (fun i hi => toN i (h.left _ hi))
  obtain ⟨G,gG,g⟩ := hp
  let Q (i x : M.obj) := OpenRel M b M.empty (tailSet M d a b x (read M G i)) ∧
    DenseRel M b M.empty (tailSet M d a b x (read M G i))
  have dd : D (base M).up (fun t => Q t.1 t.2) := by
    unfold Q
    apply dGoodTail (V.last _)
    obj311
  have k (j : N M) : Residual M a M.empty (Q j.v) :=
    good_sections h (gG.2 j).1 (gG.2 j).2 hB o
  refine (o _ dd k).mono fun x hx hh => ⟨G,⟨gG.1,fun j => ?_⟩,?_⟩
  · exact ⟨fun y hy uy =>
      let ⟨p,ps,pd,n,z⟩ := (gG.2 j).1 y ⟨hy.1,empty_sub _⟩ uy
      ⟨p,ps,pd,n,fun w hw hww => z w ⟨hw.1,empty_sub _⟩ hww⟩,
      lift_dense_tail h hx.1 (hh j).2⟩
  · exact fun y hy hold => g y ⟨hy.1,empty_sub _⟩ hold

theorem marked_graph_small {a x : M.obj} (ha : Small M a) (hx : ArrayOn M a x) : Small M x :=
  ha.image (f:=fun i => M.ordered i (read M x i)) (by obj311)
    (fun t => (hx.1 t).trans (exists_congr fun i => and_congr_right fun _ => eq_comm))

theorem inside_open {u : M.obj} (h : OpenRel M d M.empty U) : OpenRel M d u U := by
  intro y hy hh
  obtain ⟨s,hs,sd,n,ok⟩ := h y ⟨hy.1,empty_sub _⟩ hh
  exact ⟨s,hs,sd,n,fun z hz c => ok z ⟨hz.1,empty_sub _⟩ c⟩

def cylSet (M : Model.{u}) (a t : M.obj) (n : N M) (x : M.obj) :=
  cut M (Boards M a) (cylinder M t n x)

theorem mem_cylSet {t x y : M.obj} {n : N M} (hy : ArrayOn M a y) :
    M.mem y (cylSet M a t n x) ↔ cylinder M t n x y :=
  (mem_cut _ (by board311) _).trans (and_iff_right ((mem_boards _ _).mpr hy))

theorem cylSet_patch {t x : M.obj} {n : N M} (ht : Small M t) (ta : M.sub t a)
    (hx : Fits M a M.empty x) : Patch M a M.empty (cylSet M a t n x) :=
  ⟨fun _y hy h => ⟨t,ht,ta,n,fun _z hz l => (mem_cylSet hz.1).mpr fun i hi j hj =>
    ((mem_cylSet hy.1).mp h i hi j hj).trans (l i hi j hj)⟩,
    x,hx,(mem_cylSet hx.1).mpr (fun _ _ _ _ => Iff.rfl)⟩

/-- The reverse section theorem on the precise original finite mark.
No chosen family of witnesses is part of the assumptions. -/
theorem split_fromSlices (ad : AD M) (h : Split M d a b) (ha : Small M a)
    (fi : Injects M d f) (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) :
    FromSlices M d a := by
  intro P hp localP
  obtain ⟨U,openU,eqU⟩ := marked_bp_of_AD ad (empty_mark M d) fi toN
    (fun x => ¬ P x) hp.neg
  by_cases hit : ∃ z, Fits M d M.empty z ∧ M.mem z U
  · obtain ⟨z,hz,uz⟩ := hit
    obtain ⟨s,hs,sd,n,subU⟩ := openU z hz uz
    obtain ⟨t,ht,ta,exta⟩ := cyl_piece hs a
    let zA := fixSlots M a z
    let zB := fixSlots M b z
    have hA : Fits M a M.empty zA := ⟨restrict_array h.left hz.1,empty_sub _⟩
    have hB : ArrayOn M b zB := restrict_array h.right hz.1
    let catA := marked_category_of_AD ad (empty_mark M a)
      (fun i j hi hj h' => fi i j (h.left i hi) (h.left j hj) h')
      (fun i hi => toN i (h.left i hi))
    have bA := split_residual_sections ad h fi toN eqU
    obtain ⟨x,hx,cy,eqX,_⟩ := meet_two catA (cylSet_patch ht ta hA) bA
      (plain (P:=fun _ => True) (fun _ _ => True.intro))
    let y := glue M d a x zB
    have hy : Fits M d x y := glue_keeps h hx.1 hB
    have yU : M.mem y U := by
      apply subU y ⟨hy.1,empty_sub _⟩
      intro i hi k hk
      rcases (h.1 _).mp (sd _ hi) with ia | ib
      · have e := (mem_cylSet hx.1).mp cy i (exta _ hi ia) k hk
        change (M.mem k.v (read M zA i) ↔ _) at e
        rw [show zA = fixSlots M a z from rfl,read_fixed _ _ _ ia] at e
        change _ ↔ M.mem k.v (read M (glue M d a x zB) i)
        rwa [read_glue_left h x zB i ia]
      · change _ ↔ M.mem k.v (read M (glue M d a x zB) i)
        rw [read_glue_right h x zB i ib,show zB = fixSlots M b z from rfl,read_fixed _ _ _ ib]
    have mc : Mark M d x := ⟨marked_graph_small ha hx.1,y,hy⟩
    have lP := localP y hy.1
    change Residual M d (fixSlots M a (glue M d a x zB)) P at lP
    rw [fixed_glue_left h hx.1] at lP
    obtain ⟨w,_,uw,e,p⟩ := meet_two (marked_category_of_AD ad mc fi toN)
      ⟨inside_open openU,y,hy,yU⟩ eqX lP
    exact ((e.mpr uw) p).elim
  · exact eqU.mono fun w hw eq => Classical.byContradiction fun h => hit ⟨w,hw,eq.mp h⟩

theorem internal_FromSlices (ad : AD M) (ha : Small M a) (suba : M.sub a d)
    (fi : Injects M d f) (toN : ∀ i, M.mem i d → M.mem (read M f i) M.omega) :
    FromSlices M d a := by
  obtain ⟨b,hb⟩ := sep d (p:=fun i => ¬ M.mem i a) (by obj311)
  have split : Split M d a b := by
    refine ⟨fun i => ⟨?_,?_⟩,fun i ia ib => ((hb i).mp ib).2 ia⟩
    · intro hd
      by_cases ia : M.mem i a
      · exact .inl ia
      · exact .inr ((hb i).mpr ⟨hd,ia⟩)
    · exact fun h => h.elim (suba i) (fun ib => ((hb i).mp ib).1)
  exact split_fromSlices ad split ha fi toN

end IU311Internal

#print axioms IU311Internal.split_residual_sections
#print axioms IU311Internal.internal_FromSlices
