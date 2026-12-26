import IU311InternalOrbitSchedule

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2700000
set_option maxRecDepth 8000

variable {d n layout src f G L H g w : M.obj}

theorem relative_pass_good {a p : M.obj} (hx : ArrayOn M a p)
    (ad : M.sub a d) (good : ∀ j : N M, let b := finiteComplement M d a
      OpenRel M b M.empty (tailSet M d a b p (read M G j.v)) ∧
      DenseRel M b M.empty (tailSet M d a b p (read M G j.v))) :
    Residual M d p (Pass M G) := by
  let b := finiteComplement M d a
  let sp := complement_splits ad
  obtain ⟨H,ho,he⟩ := map_exists M.omega (f:=fun j => tailSet M d a b p (read M G j))
    (vTail (V.const d) (V.const a) (V.const b) (V.const p) ((V.const G).rd (V.root M)))
  apply residual_tail_lift sp hx
  refine ⟨H,⟨ho,fun j => ?_⟩,fun x hx pass j => ?_⟩
  · rw [he _ j.ok]
    exact good j
  · exact (tail_iff hx.1 _ _ _ _).mp (he _ j.ok ▸ pass j)

theorem full_mark_from_array {a p : M.obj} (sm : Small M a) (ad : M.sub a d) (ap : ArrayOn M a p) :
    Mark M d p := by
  let sp := complement_splits ad
  obtain ⟨x,hx⟩ := blank_array (finiteComplement M d a)
  exact ⟨marked_graph_small sm ap,_,glue_keeps sp ap hx.1⟩

theorem no_witness_relocated_absent {a p : M.obj} (ad : AD M)
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (rich : Rich M d layout) (pal : GenuineColors M d n layout)
    (hs : ArrayOn M d src) (inj : Injects M d src)
    (observe : ∀ x, ArrayOn M d x → read M L x = observed M n H d layout x)
    (wr : M.mem w (Cantor M))
    (no : ¬ ∃ u, Small M u ∧ M.sub u src ∧ M.mem w (Labels M d u L))
    (mark : ColoredMark M d n (presented M n d layout src) layout a p) :
    Residual M d p (fun x => ¬ M.mem w (read M L x)) := by
  let hm := full_mark_from_array mark.small mark.slots mark.array
  let cat := marked_category_of_AD ad hm fi fn'
  have bp := marked_bp_of_AD ad hm fi fn'
  have decided := decided_observed cat (movable hm rich) observe
    (fun w _ => ⟨bp _ (by obj311),bp _ (by obj311)⟩)
  rcases decided w wr with yes|absent
  · obtain ⟨b,h,iso⟩ := extract_source_mark hs inj mark.small mark.slots mark.array mark.injective
      (current_mark_legal hs inj pal mark)
    have t := (arbitrary_mark_available rich iso observe).mp yes
    have finite := mark.small.image (f:=read M h) ((V.const h).rd (V.root M)) (b:=b) iso.onto
    have small := marked_graph_small finite iso.target
    have sub : M.sub (fixSlots M b src) src := by
      intro y hy
      obtain ⟨i,ib,rfl⟩ := (iso.target.1 _).mp hy
      rw [read_fixed _ _ _ ib]
      exact (hs.1 _).mpr ⟨i,iso.bSub _ ib,rfl⟩
    exact (no ⟨_,small,sub,(mem_labels _ _ _ _).mpr ⟨wr,t⟩⟩).elim
  · exact absent

def excludeAt (M : Model.{u}) (_d _L g G w : M.obj) (j : N M) :=
  cut M (read M G j.v) (fun x => Pass M G x → read M (read M g x) j.v ≠ w)

def exclusionBank (M : Model.{u}) (d L g G w : M.obj) :=
  tab M M.omega fun j => excludeAt M d L g G w (asN M j)

theorem excludeAt_v {Γ : Type u} {A : Ctx M Γ} {j : Γ → N M} (hj : Num A j) :
    V A (fun t => excludeAt M d L g G w (j t)) :=
  vCut ((V.const G).rd hj.v)
    ((dPass (V.const G) (V.last A)).imp
      ((((V.const g).rd (V.last A)).rd hj.up.v).eq (V.const w)).neg)

theorem exclusionBank_spec (j : N M) (x : M.obj) :
    M.mem x (read M (exclusionBank M d L g G w) j.v) ↔
      M.mem x (read M G j.v) ∧ (Pass M G x → read M (read M g x) j.v ≠ w) := by
  have e := (tab_spec _ (excludeAt_v (d:=d) (L:=L) (g:=g) (G:=G) (w:=w)
    (Num.norm (V.root M)))).2 _ j.ok
  rw [asN_v] at e
  rw [exclusionBank,e,excludeAt]
  exact mem_cut _ ((dPass (V.const G) (V.root M)).imp (by obj311)) _

theorem orbit_exclusion_extension {a p : M.obj} (ad : AD M)
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (rich : Rich M d layout) (pal : GenuineColors M d n layout)
    (hs : ArrayOn M d src) (inj : Injects M d src)
    (supply : DenseColorSupply M d layout src)
    (good : RelocatedGood M d layout G src)
    (c : ContinuousEnumeration M d L g G)
    (observe : ∀ x, ArrayOn M d x → read M L x = observed M n H d layout x)
    (wr : M.mem w (Cantor M))
    (no : ¬ ∃ u, Small M u ∧ M.sub u src ∧ M.mem w (Labels M d u L))
    (mark : ColoredMark M d n (presented M n d layout src) layout a p) (j : N M) :
    ∃ b z, ColoredMark M d n (presented M n d layout src) layout b z ∧ M.sub a b ∧ M.sub p z ∧
      ∀ y, Fits M d z y → M.mem y (read M (exclusionBank M d L g G w) j.v) := by
  let hm := full_mark_from_array mark.small mark.slots mark.array
  let cat := marked_category_of_AD ad hm fi fn'
  have passed := relative_pass_good mark.array mark.slots
    (good _ _ mark.small mark.slots mark.array mark.injective (current_mark_legal hs inj pal mark))
  have avoid := no_witness_relocated_absent ad fi fn' rich pal hs inj observe wr no mark
  obtain ⟨y,hy,_,pass,absent⟩ := meet_two cat (whole_patch hm) passed avoid
  have full : Fits M d M.empty y := ⟨hy.1,empty_sub _⟩
  have not_j : read M (read M g y) j.v ≠ w := by
    intro e
    exact absent (((c.values y full pass).2 w).mpr ⟨wr,j,e⟩)
  obtain ⟨U,uo,uy,avoidU⟩ := c.bits.separate_real full pass j wr not_j
  obtain ⟨s,ss,sd,l,insideU⟩ := uo y full uy
  obtain ⟨t,tt,td,k,insideG⟩ := (c.tests.2 j).1 y full (pass j)
  obtain ⟨m,lm,km⟩ : ∃ m : N M, l ≤ m ∧ k ≤ m := by
    rcases split_lt l k with e|e
    · exact ⟨k,le_of_lt e,refl _⟩
    · exact ⟨l,refl _,e⟩
  have hd : M.sub (plusSet M s t) d := fun i hi => ((plus_mem _ _ _ _).mp hi).elim (sd i) (td i)
  obtain ⟨b,z,mark',ab,pz,e⟩ := source_fills_box hs inj pal supply mark hy (ss.union tt) hd m
  refine ⟨b,z,mark',ab,pz,fun x xfit => (exclusionBank_spec j x).mpr ⟨?_,?_⟩⟩
  · exact insideG _ ⟨xfit.1,empty_sub _⟩ (fun i hi j hj => e _ xfit _ ((plus_mem _ _ _ _).mpr (.inr hi)) j (tll hj km))
  · intro has
    apply avoidU _ ⟨xfit.1,empty_sub _⟩ has
    exact insideU _ ⟨xfit.1,empty_sub _⟩ (fun i hi j hj => e _ xfit _ ((plus_mem _ _ _ _).mpr (.inl hi)) j (tll hj lm))

/-- Genuine finite capture in the category case, on the actual model
and original stream colours. If a label has no finite witness, one
can rearrange the *same* physical ranges to omit it at every
enumerator index, contradicting invariance. No external action-space
or arbitrary choice premise is introduced. -/
theorem actual_row_direction (ad : AD M) (hn : M.mem n M.omega)
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (rich : Rich M d layout) (pal : GenuineColors M d n layout) (bl : BoardList M d L)
    (observe : ∀ x, ArrayOn M d x → read M L x = observed M n H d layout x) :
    RowDirection M d L := by
  obtain ⟨g,G,c⟩ := actual_continuous_enumeration ad fi fn' bl
  have iz := injective_board_generic ad fi fn'
  have rz : Residual M d M.empty (DenseColorSupply M d layout) := supplies_generic ad fi fn' rich
  have gz := relocated_good_generic (layout:=layout) fi fn' c.tests
  refine ((iz.and rz).and gz).mono fun src hs h w label => ?_
  have inj := h.1.1
  have rangeG := h.2 inj
  have wr := (Xh.sub (bl.2 _ hs.1)) w label
  apply Classical.byContradiction
  intro no
  let T := presented M n d layout src
  let B := exclusionBank M d L g G w
  obtain ⟨E,_,enum⟩ := padded_union_candidates hn (vector_presentation hn fi fn' hs.1 (layout:=layout))
  have step (a p : M.obj) (mark : ColoredMark M d n T layout a p) (j : N M) :
      ∃ b z, ColoredMark M d n T layout b z ∧ M.sub a b ∧ M.sub p z ∧ StageCoverage M d f n T E B j b z := by
    have first : ∃ b z, ColoredMark M d n T layout b z ∧ M.sub a b ∧ M.sub p z ∧
      (∀ i, M.mem i d → read M f i = j.v → M.mem i b) := by
      by_cases e : ∃ i, M.mem i d ∧ read M f i = j.v
      · obtain ⟨i,id',match'⟩ := e
        obtain ⟨b,y,h,ab,py,hit⟩ := source_fills_slot hs.1 inj pal h.1.2 mark id'
        exact ⟨b,y,h,ab,py,fun k kd ek => (fi _ _ id' kd (match'.trans ek.symm)) ▸ hit⟩
      · exact ⟨a,p,mark,fun _ h => h,fun _ h => h,fun i hi eq => (e ⟨i,hi,eq⟩).elim⟩
    obtain ⟨a',p',hfirst,aa,pp,slot⟩ := first
    let v := read M E j.v
    have place : ∃ b z, ColoredMark M d n T layout b z ∧ M.sub a' b ∧ M.sub p' z ∧
        (Seen M n T v → M.mem v (Values M z)) := by
      by_cases hv : Seen M n T v
      · obtain ⟨b,z,mark',ab,pz,hv'⟩ := source_places_value hs.1 inj pal rich hfirst hv
        exact ⟨b,z,mark',ab,pz,fun _ => hv'⟩
      · exact ⟨a',p',hfirst,fun _ h => h,fun _ h => h,fun h => (hv h).elim⟩
    obtain ⟨b,z,hm,ab,pz,sees⟩ := place
    obtain ⟨q,y,hq,bq,zy,inside⟩ := orbit_exclusion_extension ad fi fn' rich pal hs.1 inj h.1.2 rangeG c observe wr no hm j
    exact ⟨q,y,hq,fun _ h => bq _ (ab _ (aa _ h)),fun _ h => zy _ (pz _ (pp _ h)),
      fun i hi k => bq _ (ab _ (slot _ hi k)),fun h => subset_values zy _ (sees h),inside⟩
  obtain ⟨y,real⟩ := schedule_from_true_growth (G:=B) (E:=E) fi fn'
    (fun i hi => (pal i hi).2) (fun v hv => ((enum v).mp hv).2) step
  have same := realization_has_presentation hs.1 real
  have eq : read M L y = read M L src := by
    rw [observe _ real.array,observe _ hs.1,observed,observed,same]
  have pass : Pass M G y := fun j => ((exclusionBank_spec j y).mp (real.tests j)).1
  have inList : M.mem w (read M L y) := eq.symm ▸ label
  obtain ⟨_,j,hit⟩ := ((c.values y ⟨real.array,empty_sub _⟩ pass).2 w).mp inList
  exact (((exclusionBank_spec j y).mp (real.tests j)).2 pass) hit

end IU311Internal

#print axioms IU311Internal.actual_row_direction
