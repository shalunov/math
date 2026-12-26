import IU222Redraw
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I F i a r H Y : M.obj}

def OneOutput (M : Model.{u}) (I Y : M.obj) :=
  ∀ b, DegreesAt M I b → ∃ x : Real M, degree x = read M Y b

def changed (M : Model.{u}) (I a Y i r : M.obj) :=
  Output M I a Y (restrict M I r) ≠ Output M I a Y (replaceRow M I i r)

def Essential (M : Model.{u}) (I a Y : M.obj) :=
  ∃ F, Head M I F ∧ Typical M I (fun r => Exact M I F a r (Output M I a Y r)) ∧
    ∀ i, M.mem i I → (M.mem i F ↔ Positive M (extended M I) (changed M I a Y i))

theorem single_fin (M : Model.{u}) (b : M.obj) : FiniteIn M (single M b) := by
  obtain ⟨g,h⟩ := seq_exists M (f:=fun _ => b) (by fo)
  refine ⟨S 0,g,fun z => single_mem.trans ?_⟩
  exact ⟨fun e => ⟨0,next _,(h _).trans e.symm⟩,fun ⟨i,_,e⟩ => e.symm.trans (h _)⟩

theorem single_degree {b : M.obj} (e : ∃ x : Real M, degree x = b) :
    DegreeSet M (single M b) := fun _ u => (single_mem.mp u).symm ▸ e

theorem singleton_map (y : OneOutput M I Y) :
    ∃ H, FiniteOutput M I H ∧ ∀ a r d,
      M.mem d (Output M I a H r) ↔ d = Output M I a Y r := by
  let f := fun b => single M (read M Y b)
  have d : V (base M) f := by unfold f single; fo
  let H := array M (tupleBound M I) f
  have p (b) (h : DegreesAt M I b) : read M H b = f b := array_read (array_spec d) (tuple_bound h)
  refine ⟨H,fun b h => ?_,fun a r z => ?_⟩
  · rw [p b h]
    exact ⟨single_fin _ _,single_degree (y b h)⟩
  · rw [Output,p _ (draw_degrees _ _ _ _)]
    exact single_mem

theorem singleton_reader (m : FairFacts M) (s : FiniteSlices M) (l : CaptureFor M I)
    (c : CountableIn M I) (y : OneOutput M I Y) (a : M.obj) :
    ∃ F B, Head M I F ∧ Typical M I (fun r =>
      Exact M I F a r (Output M I a Y r) ∧
      ∀ d, M.mem d (Output M F a B r) ↔ d = Output M I a Y r) := by
  obtain ⟨H,h,e⟩ := singleton_map y
  have good := regular m s l c h a
  obtain ⟨t,_,u⟩ := realize m c good
  let F := support M I a t (Output M I a Y t)
  have ht : M.mem F (family M I a H t) :=
    (family_spec _ _ _ _ _ _).mpr ⟨_,(e a t _).mpr rfl,by rfl⟩
  have f := family_head h u.1 ht
  refine ⟨F,blockMap M I a H F,f,good.imp ?_⟩
  intro r _ v
  rw [family_eq h u v,family_spec] at ht
  obtain ⟨d,hd,hF⟩ := ht
  rw [(e _ _ _).mp hd] at hF
  have ex : Exact M I F a r (Output M I a Y r) := hF.symm ▸ support_spec _ _ _ _ _
  refine ⟨ex,fun z => ?_⟩
  rw [Output,map_apply (draw_degrees _ _ _ _)]
  change M.mem z (value M I a H F r) ↔ _
  rw [read_block h v.1 f,e]
  exact ⟨And.left,fun q => ⟨q,q.symm ▸ ex⟩⟩

theorem fresh_avoids (m : FairFacts M) (c : CountableIn M I)
    (y : OneOutput M I Y) (a i : M.obj) :
    Typical M (extended M I) (fun r =>
      ¬ Cone M (join (row M a i) (row M r I)) (Output M I a Y (restrict M I r))) := by
  apply (section_iff m.sections (ext_countable c) (extends_rows _ _) (comp_ext _ _)
    (P:=fun r => ¬ Cone M (join (row M a i) (row M r I)) (Output M I a Y (restrict M I r)))
    (by unfold Output row; fs222)).mpr
  apply typical_all
  intro r _hr
  have d := single_degree (y _ (draw_degrees M I a r))
  apply (frozen_diffuse (I:=single M I) (i:=I) (single_mem.mpr rfl)
    (row M a i) (single_fin _ _) d).subset
  intro t ht u
  obtain ⟨z,hz,w⟩ := byContradiction u
  rw [(split_inverse (extends_rows _ _) (comp_ext _ _) _hr ht).1] at hz
  rw [splice_at ((ext_mem M I I).mpr (.inr rfl)),ite_eq_right (fresh _ _)] at w
  exact ⟨z,single_mem.mpr hz,w⟩

theorem unchanged_elsewhere {B : M.obj} (f : Head M I F) (ni : ¬ M.mem i F) (a r : M.obj) :
    Output M F a B (restrict M I r) = Output M F a B (replaceRow M I i r) := by
  unfold Output
  apply congrArg (read M B)
  apply draw_congr
  intro j hj
  rw [restrict_at (f.1 j hj),replace_at (f.1 j hj),ite_eq_right (show j ≠ i from
    fun e => ni (e ▸ hj))]

theorem essential_of_inputs (m : FairFacts M) (s : FiniteSlices M) (l : CaptureFor M I)
    (c : CountableIn M I) (y : OneOutput M I Y) (a : M.obj) : Essential M I a Y := by
  obtain ⟨F,B,f,good⟩ := singleton_reader m s l c y a
  refine ⟨F,f,good.imp (fun _ _ h => h.1),fun i hi => ?_⟩
  have both := typical_pair (old_typical good) (new_typical good i)
  constructor
  · intro e hn
    have same : Typical M (extended M I) (fun r => Output M I a Y (restrict M I r) =
        Output M I a Y (replaceRow M I i r)) := hn
    obtain ⟨r,_,⟨_,v⟩,w,g⟩ := realize m (ext_countable c) (typical_pair both
      (typical_pair same (fresh_avoids m c y a i)))
    have z := ((v.1 i).mp e).2
    rw [X,replace_at hi,ite_eq_left rfl,← w] at z
    exact g z
  · intro pos
    apply byContradiction
    intro ni
    apply pos
    apply Null.subset both
    intro r _ hn h
    have q := (h.1.2 _).mpr rfl
    rw [unchanged_elsewhere f ni] at q
    exact hn ((h.2.2 _).mp q)

def Singleton (M : Model.{u}) :=
  ∀ I a Y, CountableIn M I → Rows M I a → OneOutput M I Y → Essential M I a Y

theorem singleton_conditional (M : Model.{u}) (m : FairFacts M)
    (s : FiniteSlices M) (l : ∀ J, CountableIn M J → CaptureFor M J) : Singleton M :=
  fun _ a _ c _ y => essential_of_inputs m s (l _ c) c y a

theorem essential_finite (m : FairFacts M) (s : FiniteSlices M) (f : FiniteIn M I)
    (y : OneOutput M I Y) (a : M.obj) : Essential M I a Y :=
  essential_of_inputs m s (capture_finite f) (finite_countable f) y a

theorem singleton_formula (M : Model.{u}) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ I,
      φ.holds M.mem (push I s) ↔ ∀ a Y, CountableIn M I → Rows M I a →
        OneOutput M I Y → Essential M I a Y := by
  apply D.formula
  unfold OneOutput DegreesAt ArrayOf Essential Exact X Positive extended single changed
    Output replaceRow row
  fb222

end IU222FO
