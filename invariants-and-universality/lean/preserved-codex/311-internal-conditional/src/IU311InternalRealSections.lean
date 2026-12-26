import IU311InternalSections

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800

def RealResidual (M : Model.{u}) (P : Real M → Prop) :=
  ∃ B : Real M, IU821FO.Dense B ∧ ∀ a, IU821FO.AllOpen B a → P a

theorem RealResidual.mono {P Q : Real M → Prop} (h : RealResidual M P) (e : ∀ a, P a → Q a) :
    RealResidual M Q := by
  obtain ⟨B,d,h⟩ := h
  exact ⟨B,d,fun a ha => e a (h a ha)⟩

theorem real_residual_of_chart {d u c : M.obj} (hc : Chart M d u c) {P : Real M → Prop}
    (h : Residual M d u (fun x => P (view M (read M c x)))) : RealResidual M P := by
  obtain ⟨G,tests,p⟩ := h
  obtain ⟨B,den,q⟩ := chart_test_bank hc tests
  refine ⟨B,den,fun a ha => ?_⟩
  obtain ⟨x,hx,eq⟩ := hc.onto a
  have eq' : view M (read M c x) = a := by rw [eq,view_eq]
  exact eq' ▸ p x hx (q x hx (eq'.symm ▸ ha))

theorem chart_residual_of_real {d u c : M.obj} (hc : Chart M d u c) {P : Real M → Prop}
    (h : RealResidual M P) : Residual M d u (fun x => P (view M (read M c x))) := by
  obtain ⟨B,den,r⟩ := h
  exact (chart_generic hc den).mono fun x _ h => r (view M (read M c x)) h

def oneBoard (M : Model.{u}) (i : M.obj) (a : Real M) :=
  tab M (M.singleton i) (fun _ => a.v)

theorem singleton_iff_value (M : Model.{u}) (x y : M.obj) :
    M.mem x (M.singleton y) ↔ x = y :=
  (M.pair_spec _ _ _).trans ⟨fun h => h.elim id id,Or.inl⟩

theorem singleton_read (i : M.obj) (a : Real M) :
    read M (oneBoard M i a) i = a.v :=
  (tab_spec _ (f:=fun _ => a.v) (V.const _)).2 i ((singleton_iff_value M i i).mpr rfl)

theorem oneBoard_valid (i : M.obj) (a : Real M) :
    Fits M (M.singleton i) M.empty (oneBoard M i a) := by
  refine ⟨⟨(tab_spec _ (f:=fun _ => a.v) (V.const _)).1,?_⟩,empty_sub _⟩
  intro j hj
  obtain rfl := (singleton_iff_value _ _ _).mp hj
  rw [singleton_read]
  exact (real_iff _ _).mpr ⟨a,rfl⟩

def singleChart (M : Model.{u}) (i : M.obj) :=
  tab M (Boards M (M.singleton i)) (fun x => read M x i)

theorem singleChart_eval (i x : M.obj) (hx : ArrayOn M (M.singleton i) x) :
    read M (singleChart M i) x = read M x i :=
  (tab_spec _ (f:=fun x => read M x i) (by obj311)).2 x ((mem_boards _ _).mpr hx)

theorem located_real {i x : M.obj} (hx : ArrayOn M (M.singleton i) x) :
    M.mem (read M x i) (Cantor M) :=
  hx.2 i ((singleton_iff_value M i i).mpr rfl)

theorem singleChart_valid (i : M.obj) : Chart M (M.singleton i) M.empty (singleChart M i) := by
  refine ⟨(tab_spec _ (f:=fun x => read M x i) (by obj311)).1,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [singleChart_eval i x hx.1]
    exact located_real hx.1
  · intro x y hx hy he
    apply On.ext hx.1.1 hy.1.1
    intro j hj
    have eq := (singleton_iff_value _ _ _).mp hj
    subst j
    rwa [singleChart_eval i x hx.1,singleChart_eval i y hy.1] at he
  · intro a
    have h := oneBoard_valid i a
    exact ⟨_,h,(singleChart_eval i _ h.1).trans (singleton_read i a)⟩
  · intro x hx w hw
    rw [singleChart_eval i x hx.1] at hw
    refine ⟨M.singleton i,small_one _,fun _ h => h,lo w,fun y hy h => ?_⟩
    rw [singleChart_eval i y hy.1]
    apply hw.transfer
    intro n hn
    obtain ⟨a,ha⟩ := (real_iff _ _).mp (located_real hx.1)
    obtain ⟨b,hb⟩ := (real_iff _ _).mp (located_real hy.1)
    have he := h i ((singleton_iff_value M i i).mpr rfl) n hn
    rw [ha,hb] at he
    rw [ha,hb,view_eq,view_eq]
    unfold bit
    simp only [he]
  · intro x hx a _ as n
    let xR := view M (read M x i)
    refine ⟨IU821FO.Cyl xR n,fun r hr => ?_⟩
    have h := oneBoard_valid i r
    refine ⟨oneBoard M i r,h,?_,?_⟩
    · intro j hj k hk
      have eq := (singleton_iff_value _ _ _).mp (as _ hj)
      subst j
      rw [singleton_read]
      have eq' := IU821FO.agreeCyl hr k hk
      change bit (view M (read M x i)) k = bit r k at eq'
      have e : bit (view M (read M x i)) k = 1 ↔ M.mem k.v r.v := by
        rw [eq']
        exact IU821FO.bit_one
      exact (view_mem (located_real hx.1) k).symm.trans e
    · exact (singleChart_eval i _ h.1).trans (singleton_read i r)

theorem single_residual_iff (i : M.obj) {P : Real M → Prop} :
    RealResidual M P ↔ Residual M (M.singleton i) M.empty (fun x => P (view M (read M x i))) := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · exact (chart_residual_of_real (singleChart_valid i) h).mono fun x hx hv => by
      rwa [singleChart_eval i x hx.1] at hv
  · apply real_residual_of_chart (singleChart_valid i)
    exact h.mono fun x hx h => by rwa [singleChart_eval i x hx.1]

end IU311Internal

#print axioms IU311Internal.single_residual_iff


open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4800

variable {d a b x y U : M.obj}

theorem fixed_glue_right (h : Split M d a b) (hy : ArrayOn M b y) :
    fixSlots M b (glue M d a x y) = y := by
  apply On.ext (tab_spec _ (f:=read M (glue M d a x y)) (by obj311)).1 hy.1
  intro i hi
  change read M (fixSlots M b (glue M d a x y)) i = read M y i
  rw [read_fixed _ _ _ hi,read_glue_right h x y i hi]

theorem glue_rebuild (h : Split M d a b) (hx : ArrayOn M a x) {z : M.obj}
    (hz : Fits M d x z) : glue M d a x (fixSlots M b z) = z := by
  apply On.ext (glue_spec _ _ _ _).1 hz.1.1
  intro i hi
  rcases (h.1 _).mp hi with ai | bi
  · rw [read_glue_left h x _ i ai,reads_mark hz hx i ai]
  · rw [read_glue_right h x _ i bi,read_fixed _ _ _ bi]

def tailLift (M : Model.{u}) (d b U : M.obj) :=
  cut M (Boards M d) (fun z => M.mem (fixSlots M b z) U)

theorem mem_tailLift {z : M.obj} (hz : ArrayOn M d z) :
    M.mem z (tailLift M d b U) ↔ M.mem (fixSlots M b z) U := by
  unfold tailLift
  exact (mem_cut _ (by cross311) _).trans (and_iff_right ((mem_boards _ _).mpr hz))

theorem vTailLift {Γ : Type u} {A : Ctx M Γ} {U : Γ → M.obj} (hU : V A U) :
    V A (fun s => tailLift M d b (U s)) := by
  unfold tailLift
  exact vCut (V.const _) ((vFix (V.const _) (V.last A)).mem hU.up)

theorem residual_tail_lift (h : Split M d a b) (hx : ArrayOn M a x) {P : M.obj → Prop}
    (hp : Residual M b M.empty (fun y => P (glue M d a x y))) : Residual M d x P := by
  obtain ⟨G,t,p⟩ := hp
  obtain ⟨H,hH,hE⟩ := map_exists M.omega
    (f:=fun i => tailLift M d b (read M G i)) (vTailLift ((V.const _).rd (V.root M)))
  refine ⟨H,⟨hH,fun i => ?_⟩,?_⟩
  · rw [hE _ i.ok]
    refine ⟨?_,lift_dense_tail h hx ?_⟩
    · intro z hz uz
      have iz := restrict_array h.right hz.1
      obtain ⟨s,hs,sb,n,hit⟩ := (t.2 i).1 _ ⟨iz,empty_sub _⟩ ((mem_tailLift hz.1).mp uz)
      refine ⟨s,hs,fun j hj => h.right j (sb j hj),n,fun w hw cw => (mem_tailLift hw.1).mpr ?_⟩
      have iw := restrict_array h.right hw.1
      apply hit _ ⟨iw,empty_sub _⟩
      intro j hj k hk
      rw [read_fixed _ _ _ (sb j hj),read_fixed _ _ _ (sb j hj)]
      exact cw j hj k hk
    · intro z hz s hs sb n
      obtain ⟨w,hw,cw,uw⟩ := (t.2 i).2 z hz s hs sb n
      have hW := glue_keeps h hx hw.1
      refine ⟨w,hw,cw,(tail_iff hw.1 _ _ _ _).mpr ((mem_tailLift hW.1).mpr ?_)⟩
      rwa [fixed_glue_right h hw.1]
  · intro z hz hpass
    rw [← glue_rebuild h hx hz]
    apply p _ ⟨restrict_array h.right hz.1,empty_sub _⟩
    intro j
    have u := hpass j
    rw [hE _ j.ok] at u
    exact (mem_tailLift hz.1).mp u

theorem residual_tail_pull (h : Split M d a b) (hx : ArrayOn M a x) {P : M.obj → Prop}
    (hp : Residual M d x P) : Residual M b M.empty (fun y => P (glue M d a x y)) := by
  obtain ⟨G,gG,p⟩ := hp
  obtain ⟨H,hH,e⟩ := map_exists M.omega
    (f:=fun i => tailSet M d a b x (read M G i))
    (vTail (V.const _) (V.const _) (V.const _) (V.const _) ((V.const _).rd (V.root M)))
  refine ⟨H,⟨hH,fun i => ?_⟩,?_⟩
  · rw [e _ i.ok]
    refine ⟨?_,?_⟩
    · intro y hy u
      obtain ⟨s,hs,sd,n,he⟩ := (gG.2 i).1 _ (glue_keeps h hx hy.1)
        ((tail_iff hy.1 _ _ _ _).mp u)
      obtain ⟨t,ht,tb,hsub⟩ := cyl_piece hs b
      refine ⟨t,ht,tb,n,fun z hz c => (tail_iff hz.1 _ _ _ _).mpr (he _ (glue_keeps h hx hz.1) ?_)⟩
      intro j hj k hk
      rcases (h.1 _).mp (sd _ hj) with ja | jb
      · rw [read_glue_left h x y j ja,read_glue_left h x z j ja]
      · rw [read_glue_right h x y j jb,read_glue_right h x z j jb]
        exact c j (hsub _ hj jb) k hk
    · intro y hy s hs sb n
      obtain ⟨z,hz,cy,m⟩ := (gG.2 i).2 _ (glue_keeps h hx hy.1) s hs
        (fun _ hi => h.right _ (sb _ hi)) n
      have fz := restrict_array h.right hz.1
      refine ⟨_,⟨fz,empty_sub _⟩,?_,(tail_iff fz _ _ _ _).mpr ?_⟩
      · intro j hj k hk
        have eq := cy j hj k hk
        rwa [read_glue_right h x y j (sb _ hj),← read_fixed b z j (sb _ hj)] at eq
      · rwa [glue_rebuild h hx hz]
  · intro y hy pass
    apply p _ (glue_keeps h hx hy.1)
    intro i
    have m := pass i
    rw [e _ i.ok] at m
    exact (tail_iff hy.1 _ _ _ _).mp m

end IU311Internal

#print axioms IU311Internal.residual_tail_lift
#print axioms IU311Internal.residual_tail_pull
