import IU632Pattern

/-! A fixed enumeration of the tags identifies their position injections
with exactly the patterns using those tags. All maps are internal graphs. -/
open IU16410 IU823FO
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}} {κ y e u t : M.obj} {k n : N M}
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

def Label (k _n : N M) (e u t : M.obj) :=
  ∀ i, M.mem i k.v → read M t (read M u i) = read M e i

private theorem place (hy : sub M.mem y κ) (he : InjTuple M k y e)
    (onto : ∀ a, M.mem a y → ∃ i, M.mem i k.v ∧ read M e i = a)
    (hu : InjTuple M k n.v u) :
    ∃ t, Pattern n κ t ∧ Tags n κ t y ∧ Label k n e u t := by
  let R := fun j a => ∃ i, M.mem i k.v ∧ read M u i = j ∧ read M e i = a
  let F := fun j => pick κ (R j)
  have d : V (base M) F := by
    apply V.pick (r:=R) (V.const _)
    unfold R
    fo
  have assigned (i) (hi : M.mem i k.v) : F (read M u i) = read M e i := by
    apply pick_spec (p:=R (read M u i)) ⟨i,hi,rfl,rfl⟩
    rintro _ ⟨l,hl,eq,rfl⟩
    rw [hu.2 l i hl hi eq]
  have used (j) (h : F j ≠ κ) : R j (F j) :=
    ((pick_iff κ (R j) (F j)).mp rfl).elim And.left (fun w => (h w.1).elim)
  have typed (j) : M.mem (F j) (M.succ κ) := by
    apply (mem_succ _ _ _).mpr
    by_cases a : F j = κ
    · exact .inr a
    obtain ⟨i,hi,_,w⟩ := used j a
    exact .inl (w ▸ hy _ (Slot.entry he.1 hi).1)
  obtain ⟨t,ht,act⟩ := graph_exists_on (M:=M) n.v (B:=fun a => M.mem a (M.succ κ))
    d (fun j _ => typed j)
  have eq (j) (hj : M.mem j n.v) : read M t j = F j := read_spec ht (act _ hj)
  have label : Label k n e u t := fun i hi =>
    (eq _ (Slot.entry hu.1 hi).1).trans (assigned i hi)
  refine ⟨t,⟨ht,?_⟩,?_,label⟩
  · intro j l hj hl ne same
    rw [eq _ hj] at ne same
    rw [eq _ hl] at same
    obtain ⟨a,ha,ja,ea⟩ := used j ne
    obtain ⟨b,hb,lb,eb⟩ := used l (fun h => ne (same.trans h))
    have ab := he.2 a b ha hb (ea.trans (same.trans eb.symm))
    exact ja.symm.trans ((congrArg (read M u) ab).trans lb)
  intro a
  constructor
  · intro ha
    obtain ⟨i,hi,w⟩ := onto a ha
    exact ⟨fun h => mem_irrefl M _ (h ▸ hy _ ha),_,(Slot.entry hu.1 hi).1,(label i hi).trans w⟩
  rintro ⟨ne,j,hj,rfl⟩
  rw [eq _ hj] at ne ⊢
  obtain ⟨i,hi,_,e⟩ := used j ne
  exact e ▸ (Slot.entry he.1 hi).1

private theorem place_unique {v : M.obj} (hk : M.Ordinal κ)
    (onto : ∀ a, M.mem a y → ∃ i, M.mem i k.v ∧ read M e i = a)
    (hu : InjTuple M k n.v u) (p : Pattern n κ t) (q : Pattern n κ v)
    (a : Tags n κ t y) (b : Tags n κ v y)
    (h : Label k n e u t) (g : Label k n e u v) : t = v := by
  have agree {t v} (p : Pattern n κ t) (a : Tags n κ t y)
      (h : Label k n e u t) (g : Label k n e u v) (j) (hj : M.mem j n.v)
      (ne : read M t j ≠ κ) : read M t j = read M v j := by
    obtain ⟨i,hi,ei⟩ := onto _ ((a _).mpr ⟨ne,j,hj,rfl⟩)
    have pos := p.2 _ _ hj (Slot.entry hu.1 hi).1 ne ((h i hi).trans ei).symm
    rw [pos,h i hi,g i hi]
  have same (j) (hj : M.mem j n.v) : read M t j = read M v j := by
    by_cases ht : read M t j = κ
    · by_cases hv : read M v j = κ
      · exact ht.trans hv.symm
      exact (agree q b g h j hj hv).symm
    exact agree p a h g j hj ht
  rcases slot_linear (ordinal_succ hk) p.1 q.1 with r|⟨j,hj,w,_⟩|⟨j,hj,w,_⟩
  · exact r
  · rw [same j hj] at w; exact (mem_irrefl M _ w).elim
  · rw [same j hj] at w; exact (mem_irrefl M _ w).elim

private theorem locate (he : InjTuple M k y e) (p : Pattern n κ t)
    (a : Tags n κ t y) : ∃! u, InjTuple M k n.v u ∧ Label k n e u t := by
  let R := fun i j => M.mem j n.v ∧ read M t j = read M e i
  let F := fun i => pick M.empty (R i)
  have d : V (base M) F := by
    apply V.pick (r:=R) (V.const _)
    unfold R
    fo
  have unique (i) (hi : M.mem i k.v) (j l) (hj : R i j) (hl : R i l) : j = l := by
    have ne := ((a _).mp (Slot.entry he.1 hi).1).1
    exact p.2 _ _ hj.1 hl.1 (fun h => ne (hj.2.symm.trans h)) (hj.2.trans hl.2.symm)
  have eq (i) (hi : M.mem i k.v) : R i (F i) := by
    obtain ⟨_,j,hj,r⟩ := (a _).mp (Slot.entry he.1 hi).1
    have h : R i j := ⟨hj,r⟩
    have e : F i = j := pick_spec h (fun l hl => unique i hi l j hl h)
    rwa [e]
  obtain ⟨u,hu,act⟩ := graph_exists_on (M:=M) k.v (B:=fun j => M.mem j n.v) d
    (fun i hi => (eq i hi).1)
  have w : Label k n e u t := fun i hi => by rw [read_spec hu (act i hi)]; exact (eq i hi).2
  have inj : InjTuple M k n.v u :=
    ⟨hu,fun i j hi hj e => he.2 _ _ hi hj ((w i hi).symm.trans
      ((congrArg (read M t) e).trans (w j hj)))⟩
  refine ⟨u,⟨inj,w⟩,?_⟩
  rintro v ⟨hv,z⟩
  exact tuple_eq hv inj fun i hi => unique i hi _ _
    ⟨(Slot.entry hv.1 hi).1,z i hi⟩ ⟨(Slot.entry hu hi).1,w i hi⟩

/-- The graph for a particular enumeration e is exactly the labeling
relation restricted to the two indicated sets. -/
theorem placement_labels_via (hk : M.Ordinal κ) (hy : sub M.mem y κ)
    (he : graph M.mem e (fun i => M.mem i k.v) (fun a => M.mem a y))
    (bij : ∀ a, M.mem a y → ∃! i, M.mem i k.v ∧ app M.mem e i a)
    {X : M.obj} (hx : ∀ u, M.mem u X ↔ InjTuple M k n.v u) :
    ∃ S, (∀ t, M.mem t S ↔ Pattern n κ t ∧ Tags n κ t y) ∧
      ∃ b, graph M.mem b (fun u => M.mem u X) (fun t => M.mem t S) ∧
        (∀ t, M.mem t S → ∃! u, M.mem u X ∧ app M.mem b u t) ∧
        ∀ u t, app M.mem b u t ↔ M.mem u X ∧ M.mem t S ∧ Label k n e u t := by
  have en : InjTuple M k y e := by
    refine ⟨he,?_⟩
    intro i j hi hj eq
    obtain ⟨hi',ai⟩ := Slot.entry he hi
    have aj := (Slot.entry he hj).2
    rw [← eq] at aj
    exact (bij _ hi').unique ⟨hi,(app_iff _ _ _ _).mpr ai⟩ ⟨hj,(app_iff _ _ _ _).mpr aj⟩
  have onto (a) (ha : M.mem a y) : ∃ i, M.mem i k.v ∧ read M e i = a := by
    obtain ⟨i,⟨hi,ap⟩,_⟩ := bij a ha
    exact ⟨i,hi,read_spec he ap⟩
  obtain ⟨I,hI⟩ := slot_set M n (M.succ κ)
  obtain ⟨S,hS⟩ := sep (M:=M) I (p:=fun t => Pattern n κ t ∧ Tags n κ t y)
    (by unfold Pattern Slot graph ExistsUnique Tags; simp only [op_iff,app_iff]; fo)
  have spec (t) : M.mem t S ↔ Pattern n κ t ∧ Tags n κ t y :=
    (hS t).trans ⟨And.right,fun z => ⟨(hI t).mpr z.1.1,z⟩⟩
  let R := fun u t => M.mem t S ∧ Label k n e u t
  let F := fun u => pick M.empty (R u)
  have d : V (base M) F := by
    apply V.pick (r:=R) (V.const _)
    unfold R Label
    fo
  have rule (u) (hu : M.mem u X) (t) : R u t ↔ F u = t := by
    have inj := (hx _).mp hu
    obtain ⟨v,p,a,l⟩ := place hy en onto inj
    have h : R u v := ⟨(spec v).mpr ⟨p,a⟩,l⟩
    have unique (s) (w : R u s) : s = v := by
      obtain ⟨q,b⟩ := (spec _).mp w.1
      exact place_unique hk onto inj q p b a w.2 l
    have e : F u = v := pick_spec h unique
    rw [e]
    exact ⟨fun w => (unique _ w).symm,by rintro rfl; exact h⟩
  obtain ⟨b,hb,act⟩ := graph_exists_on (M:=M) X (B:=fun t => M.mem t S) d
    (fun u hu => ((rule u hu _).mpr rfl).1)
  have graph_rule (u t) : app M.mem b u t ↔ M.mem u X ∧ M.mem t S ∧ Label k n e u t := by
    constructor
    · intro ap
      obtain ⟨i,j,hi,_,e⟩ := hb.1 _ ((app_iff _ _ _ _).mp ap)
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) ((op_iff _ _ _ _).mp e)
      exact ⟨hi,(rule _ hi _).mpr ((read_spec hb (act _ hi)).symm.trans (read_spec hb ap))⟩
    · rintro ⟨hu,h⟩
      rw [← (rule u hu t).mp h]
      exact act u hu
  refine ⟨S,spec,b,hb,?_,graph_rule⟩
  intro t ht
  obtain ⟨p,a⟩ := (spec _).mp ht
  obtain ⟨u,⟨hu,l⟩,unique⟩ := locate en p a
  have ux := (hx u).mpr hu
  refine ⟨u,⟨ux,(graph_rule _ _).mpr ⟨ux,ht,l⟩⟩,?_⟩
  rintro v ⟨hv,ap⟩
  exact unique v ⟨(hx v).mp hv,((graph_rule _ _).mp ap).2.2⟩

theorem placement_labels (hk : M.Ordinal κ) (hy : sub M.mem y κ)
    (he : Equinumerous M k.v y) {X : M.obj} (hx : ∀ u, M.mem u X ↔ InjTuple M k n.v u) :
    ∃ S, (∀ t, M.mem t S ↔ Pattern n κ t ∧ Tags n κ t y) ∧ Equinumerous M X S := by
  obtain ⟨_,h,w⟩ := he
  obtain ⟨S,s,b,g,i,_⟩ := placement_labels_via hk hy h w hx
  exact ⟨S,s,b,g,i⟩

end InvariantsUniversality.Chapter6.InternalJ
