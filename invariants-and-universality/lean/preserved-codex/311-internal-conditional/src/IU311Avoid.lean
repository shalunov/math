import IU311Cross
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

variable {q d p x w k u : M.obj}

theorem singleton_iff (x y : M.obj) : M.mem y (M.singleton x) ↔ y = x := by
  rw [Sets.singleton, M.pair_spec, or_self]

theorem small_one (x : M.obj) : Small M (M.singleton x) := by
  obtain ⟨f,hf,he⟩ := map_exists (M.singleton x) (V.const M.empty)
  refine ⟨1,f,hf,fun i j hi hj _ =>
    ((singleton_iff _ _).mp hi).trans ((singleton_iff _ _).mp hj).symm,?_⟩
  intro i hi
  rw [he _ hi]
  exact next (0 : N M)

theorem plain {P : M.obj → Prop} (h : ∀ x, Fits M d u x → P x) :
    Residual M d u P := by
  obtain ⟨f,hf,he⟩ := map_exists M.omega (V.const (Boards M d))
  refine ⟨f,⟨hf,fun n => ?_⟩,fun x hx _ => h _ hx⟩
  rw [he _ n.ok]
  refine ⟨fun _ _ _ => ⟨M.empty,small_empty M,empty_sub _,0,fun y hy _ =>
    (mem_boards _ _).mpr hy.1⟩,?_⟩
  intro x hx _ _ _ _
  exact ⟨x,hx,fun _ _ _ _ => Iff.rfl,(mem_boards _ _).mpr hx.1⟩

theorem restrict_array (hd : M.sub d q) (hp : ArrayOn M q p) :
    ArrayOn M d (fixSlots M d p) := by
  obtain ⟨ht,he⟩ := tab_spec d (f:=read M p) (by obj311)
  refine ⟨ht,fun i hi => ?_⟩
  rw [fixSlots,he i hi]
  exact hp.2 _ (hd _ hi)

theorem restrict_eq (hd : M.sub d q) (hp : ArrayOn M q p)
    (hx : Fits M q (fixSlots M d p) x) : fixSlots M d x = fixSlots M d p := by
  apply On.ext (restrict_array hd hx.1).1 (restrict_array hd hp).1
  intro i hi
  unfold fixSlots
  rw [(tab_spec d (f:=read M x) (by obj311)).2 i hi,
      (tab_spec d (f:=read M p) (by obj311)).2 i hi,agrees_fixed hd hx i hi]

def offBit (M : Model.{u}) (r w : M.obj) (n : N M) :=
  cut M M.omega fun a => (a = n.v ∧ ¬ M.mem a w) ∨ (a ≠ n.v ∧ M.mem a r)

theorem avoid_point (hk : M.mem k q) (ho : ¬ M.mem k d) (p w : M.obj) :
    Residual M q (fixSlots M d p) (fun x => read M x k ≠ w) := by
  by_cases hw : M.mem w (Cantor M)
  · let U := cut M (Boards M q) fun x => read M x k ≠ w
    have spec (x) (hx : ArrayOn M q x) : M.mem x U ↔ read M x k ≠ w :=
      (mem_cut _ (by obj311) x).trans (and_iff_right ((mem_boards _ _).mpr hx))
    obtain ⟨f,hf,he⟩ := map_exists M.omega (V.const U)
    refine ⟨f,⟨hf,fun i => ?_⟩,fun x hx h => (spec _ hx.1).mp (he _ (0 : N M).ok ▸ h 0)⟩
    rw [he _ i.ok]
    constructor
    · intro x hx hu
      have hn := (spec _ hx.1).mp hu
      have diff : ∃ n : N M, ¬ (M.mem n.v (read M x k) ↔ M.mem n.v w) := by
        apply Classical.byContradiction
        intro h
        apply hn
        apply M.ext
        intro a
        by_cases ha : M.mem a M.omega
        · exact Classical.byContradiction fun e => h ⟨⟨a,ha⟩,e⟩
        · exact ⟨fun g => (ha ((M.power_spec _ _).mp (hx.1.2 _ hk) _ g)).elim,
            fun g => (ha ((M.power_spec _ _).mp hw _ g)).elim⟩
      obtain ⟨n,hne⟩ := diff
      refine ⟨M.singleton k,small_one k,fun j hj => (singleton_iff k j).mp hj ▸ hk,
        S n,fun y hy hc => (spec _ hy.1).mpr fun e => hne ?_⟩
      rw [← e]
      exact hc k ((singleton_iff _ _).mpr rfl) n (next _)
    · intro x hx a _ ha n
      let z := offBit M (read M x k) w n
      have mem (i) : M.mem i z ↔ M.mem i M.omega ∧
          ((i = n.v ∧ ¬ M.mem i w) ∨ (i ≠ n.v ∧ M.mem i (read M x k))) :=
        mem_cut _ (by obj311) _
      obtain ⟨y,hy,ey⟩ := map_exists q (f:=fun j => if j = k then z else read M x j)
        (by apply V.ite <;> obj311)
      have arr : ArrayOn M q y := by
        refine ⟨hy,fun j hj => ?_⟩
        rw [ey _ hj]
        split
        · exact (M.power_spec _ _).mpr fun i hi => ((mem i).mp hi).1
        · exact hx.1.2 j hj
      refine ⟨y,⟨arr,?_⟩,?_,(spec _ arr).mpr ?_⟩
      · intro t ht
        have on := (tab_spec d (f:=read M p) (by obj311)).1
        obtain ⟨j,hj,rfl⟩ := (on t).mp ht
        have h := hx.2 _ ht
        obtain ⟨l,hl,e⟩ := (hx.1.1 _).mp h
        obtain ⟨rfl,eq⟩ := op_inj e
        exact (hy _).mpr ⟨j,hl,by rw [ey _ hl,ite_eq_right (show j ≠ k from fun e => ho (e ▸ hj)),eq]⟩
      · intro j hj m hm
        rw [ey _ (ha _ hj)]
        split
        · subst j
          have hn : m.v ≠ n.v := fun e => ne_of_lt hm (N.ext e)
          rw [mem, and_iff_right m.ok, and_iff_right hn, iff_false_intro hn, false_and, false_or]
        · exact Iff.rfl
      · rw [ey _ hk,ite_eq_left rfl]
        intro h
        have bit := mem n.v
        rw [h] at bit
        simp only [and_iff_right n.ok, true_and, ne_eq, not_true_eq_false, false_and, or_false] at bit
        exact (iff_not_self bit)
  · exact plain fun _ hx h => hw (h ▸ hx.1.2 _ hk)


def BadHit (M : Model.{u}) (q d k L : M.obj) :=
  cut M (Boards M q) fun x => M.mem (read M x k) (read M L (fixSlots M d x))

theorem avoid_list {L : M.obj} (hl : BoardList M d L) (hd : M.sub d q)
    (hk : M.mem k q) (ho : ¬ M.mem k d) (ku : FromSlices M q d)
    (inter : ∀ p, ArrayOn M q p → OmegaMeet M q (fixSlots M d p)) :
    Residual M q M.empty (fun x => ¬ M.mem x (BadHit M q d k L)) := by
  apply ku
  · unfold BadHit
    cross311
  intro p hp
  obtain ⟨t,_,ht⟩ := hl.2 _ (restrict_array hd hp)
  have a := inter p hp (fun i x => read M x k ≠ read M t i) (by obj311)
    (fun _ => avoid_point hk ho _ _)
  refine a.mono fun x hx ha hb => ?_
  rw [BadHit,mem_cut _ (by cross311),restrict_eq hd hp hx] at hb
  obtain ⟨i,hi⟩ := ((ht _).mp hb.2).2
  exact ha i hi.symm

def Misses (M : Model.{u}) (d L : M.obj) :=
  cut M (Boards M d) fun p => ¬ (∀ w, M.mem w (read M L p) ↔
    ∃ u, Small M u ∧ M.sub u p ∧ M.mem w (Labels M d u L))

/-- The only well-ordered union principle needed per exception family.
Its realization on this model and topology is an outstanding dependency. -/
def Unite (M : Model.{u}) (d I : M.obj) :=
  M.Ordinal I → ∀ F, On M I F →
    (∀ i, M.mem i I → Residual M d M.empty (fun p => ¬ M.mem p (read M F i))) →
    Residual M d M.empty (fun p => ∀ i, M.mem i I → ¬ M.mem p (read M F i))

theorem unite_intrinsic {I : M.obj} (hi : M.Ordinal I) (un : Unite M d I)
    (E : M.obj → M.obj) (h : V (base M) E)
    (per : ∀ i, M.mem i I → Residual M d M.empty (fun p => ¬ M.mem p (E i))) :
    Residual M d M.empty (fun p => ∀ i, M.mem i I → ¬ M.mem p (E i)) := by
  obtain ⟨F,hF,he⟩ := map_exists I h
  have good (i) (h : M.mem i I) :
      Residual M d M.empty (fun p => ¬ M.mem p (read M F i)) := by
    rw [he i h]
    exact per i h
  exact (un hi _ hF good).mono fun p _ hp i h => by rw [← he i h]; exact hp i h

theorem unite_hits {I F : M.obj} (hi : M.Ordinal I) (un : Unite M q I)
    (hf : ∀ i, M.mem i I → BoardList M d (read M F i)) (hd : M.sub d q)
    (hk : M.mem k q) (ho : ¬ M.mem k d) (ku : FromSlices M q d)
    (inter : ∀ p, ArrayOn M q p → OmegaMeet M q (fixSlots M d p)) :
    Residual M q M.empty (fun x => ∀ i, M.mem i I → ¬ M.mem x (BadHit M q d k (read M F i))) :=
  unite_intrinsic hi un _ (by unfold BadHit; cross311)
    fun i h => avoid_list (hf i h) hd hk ho ku inter

theorem unite_cross {I F R a b c f e g : M.obj} (hi : M.Ordinal I) (un : Unite M q I)
    (hl : ∀ i, M.mem i I → PinRules M q a d f (read M F i))
    (hr : ∀ i, M.mem i I → PinRules M q b e g (read M R i))
    (hc : ∀ i, M.mem i c ↔ M.mem i a ∧ M.mem i b)
    (ku : ToSlices M q a b c e g) (ku' : ToSlices M q b a c d f)
    (dl : ∀ i, M.mem i I → ∀ p, ArrayOn M q p → Decided M d (place M d c f p) (read M F i))
    (dr : ∀ i, M.mem i I → ∀ p, ArrayOn M q p → Decided M e (place M e c g p) (read M R i)) :
    Residual M q M.empty (fun x => ∀ i, M.mem i I →
      ¬ M.mem x (BadCross M q a b c d f (read M F i) e g (read M R i))) :=
  unite_intrinsic hi un _ (by unfold BadCross Cross Side; cross311)
    fun i h => cross_residual (hl i h) (hr i h) hc ku ku' (dl i h) (dr i h)

end IU311Internal
