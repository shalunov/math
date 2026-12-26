import IU632Compose

/-! Internal finite sequences of ordinal tags, in first-difference order. -/
open IU16410 IU823FO
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def Slot (M : Model.{u}) (n : N M) (K t : M.obj) :=
  graph M.mem t (fun i => M.mem i n.v) (fun x => M.mem x K)

def Before (M : Model.{u}) (n : N M) (t u : M.obj) :=
  ∃ i, M.mem i n.v ∧ M.mem (read M t i) (read M u i) ∧
    ∀ j, M.mem j i → read M t j = read M u j

theorem mem_succ (M : Model.{u}) (a x : M.obj) : M.mem x (M.succ a) ↔ M.mem x a ∨ x = a := by
  unfold Sets.succ Sets.singleton
  simp only [M.union_spec, M.pair_spec]
  constructor
  · rintro ⟨b,rfl|rfl,h⟩
    · exact .inl h
    · exact .inr (((M.pair_spec _ _ _).mp h).elim id id)
  · rintro (h|rfl)
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,(M.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem ordinal_succ {K : M.obj} (hk : M.Ordinal K) : M.Ordinal (M.succ K) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj
    apply (mem_succ M K j).mpr
    rcases (mem_succ M _ _).mp hi with hi|rfl
    · exact .inl (hk.1 i hi j hj)
    · exact .inl hj
  · intro i hi
    rcases (mem_succ M _ _).mp hi with hi|rfl
    · exact hk.2.1 i hi
    · exact hk.1
  · intro i j hi hj
    rcases (mem_succ M _ _).mp hi with hi|rfl <;>
      rcases (mem_succ M _ _).mp hj with hj|rfl
    · exact hk.2.2 _ _ hi hj
    · exact .inr (.inl hi)
    · exact .inr (.inr hj)
    · exact .inl rfl

theorem nat_ordinal (n : N M) : M.Ordinal n.v := by
  apply D.ind (r := fun i => M.Ordinal i.v) _ _ (fun _ h => ordinal_succ h) n
  · unfold Sets.Ordinal Sets.isTrans Sets.sub
    fo
  · exact ⟨fun x hx => (M.empty_spec x hx).elim, fun x hx => (M.empty_spec x hx).elim,
      fun x _ hx => (M.empty_spec x hx).elim⟩

theorem Slot.entry {n : N M} {K t i : M.obj} (ht : Slot M n K t) (hi : M.mem i n.v) :
    M.mem (read M t i) K ∧ M.mem (M.ordered i (read M t i)) t := by
  obtain ⟨b,⟨hb,h⟩,_⟩ := ht.2 i hi
  rw [read_spec ht h]
  exact ⟨hb,(app_iff M _ _ _).mp h⟩

theorem slot_set (M : Model.{u}) (n : N M) (K : M.obj) :
    ∃ I, ∀ t, M.mem t I ↔ Slot M n K t := by
  let B := M.sUnion (M.pair n.v K)
  obtain ⟨I,hI⟩ := sep (M := M) (M.power (M.power (M.power B))) (p := Slot M n K)
    (by unfold Slot graph ExistsUnique; simp only [app_iff,op_iff]; fo)
  refine ⟨I,fun t => (hI t).trans ⟨And.right,fun ht => ⟨(M.power_spec _ _).mpr ?_,ht⟩⟩⟩
  intro p hp
  obtain ⟨i,b,hi,hb,hop⟩ := ht.1 _ hp
  obtain rfl := (op_iff M _ _ _).mp hop
  have ei : M.mem i B := (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),hi⟩
  have eb : M.mem b B := (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),hb⟩
  apply (M.power_spec _ _).mpr
  intro a ha
  apply (M.power_spec _ _).mpr
  intro y hy
  rcases (M.pair_spec _ _ _).mp ha with rfl|rfl <;>
    rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption

private theorem slot_sub {n : N M} {K t u : M.obj} (ht : Slot M n K t) (hu : Slot M n K u)
    (e : ∀ i, M.mem i n.v → read M t i = read M u i) : M.sub t u := by
  intro p hp
  obtain ⟨i,b,hi,_,hop⟩ := ht.1 _ hp
  have h : app M.mem t i b := ⟨p,hp,hop⟩
  rw [(op_iff M _ _ _).mp hop, ← read_spec ht h, e i hi]
  exact (hu.entry hi).2

theorem slot_linear {n : N M} {K t u : M.obj} (hk : M.Ordinal K)
    (ht : Slot M n K t) (hu : Slot M n K u) :
    t = u ∨ Before M n t u ∨ Before M n u t := by
  obtain ⟨A,hA⟩ := sep (M := M) n.v (p := fun i => read M t i ≠ read M u i) (by fo)
  by_cases ha : A = M.empty
  · have e (i) (hi : M.mem i n.v) : read M t i = read M u i := by
      apply Classical.byContradiction
      exact fun h => M.empty_spec _ (ha ▸ (hA i).mpr ⟨hi,h⟩)
    exact .inl (M.ext _ _ fun p => ⟨slot_sub ht hu e p,
      slot_sub hu ht (fun i hi => (e i hi).symm) p⟩)
  obtain ⟨i,hi,hmin⟩ := M.foundation A ha
  obtain ⟨hin,hd⟩ := (hA i).mp hi
  have eq (j) (hj : M.mem j i) : read M t j = read M u j := by
    apply Classical.byContradiction
    exact fun h => hmin _ hj ((hA j).mpr ⟨(nat_ordinal n).1 i hin j hj,h⟩)
  right
  rcases hk.2.2 _ _ (ht.entry hin).1 (hu.entry hin).1 with e|h|h
  · exact (hd e).elim
  · exact .inl ⟨i,hin,h,eq⟩
  · exact .inr ⟨i,hin,h,fun j hj => (eq j hj).symm⟩

/-- Minimize one more coordinate while preserving the entire least prefix.
The induction ranges over the model's own natural numbers. -/
theorem slot_min {n : N M} {K S : M.obj} (hk : M.Ordinal K)
    (hs : ∀ t, M.mem t S → Slot M n K t) (hne : ∃ t, M.mem t S) :
    ∃ t, M.mem t S ∧ ∀ u, M.mem u S → ¬ Before M n u t := by
  apply D.ind (r := fun k => k ≤ n →
    ∃ t, M.mem t S ∧ ∀ u, M.mem u S → ¬ Before M k u t) _ _ _ n (refl n)
  · unfold Before
    fo
  · obtain ⟨t,ht⟩ := hne
    exact fun _ => ⟨t,ht,fun _ _ ⟨i,hi,_⟩ => M.empty_spec i hi⟩
  intro k ih hkn
  have hk' : k < n := Sle.mp hkn
  obtain ⟨t,ht,hm⟩ := ih (le_of_lt hk')
  obtain ⟨B,hB⟩ := sep (M := M) K (p := fun b => ∃ v, M.mem v S ∧
    (∀ j, M.mem j k.v → read M v j = read M t j) ∧ b = read M v k.v) (by fo)
  have hneB : M.mem (read M t k.v) B :=
    (hB _).mpr ⟨((hs t ht).entry hk').1,t,ht,fun _ _ => rfl,rfl⟩
  obtain ⟨b,hb,hmin⟩ := M.foundation B (fun e => M.empty_spec _ (e ▸ hneB))
  obtain ⟨hbK,v,hv,he,rfl⟩ := (hB b).mp hb
  refine ⟨v,hv,?_⟩
  rintro u hu ⟨i,hi,hlt,hpre⟩
  rcases (mem_succ M k.v i).mp hi with hi|rfl
  · rw [he i hi] at hlt
    exact hm u hu ⟨i,hi,hlt,fun j hj => (hpre j hj).trans (he j ((nat_ordinal k).1 i hi j hj))⟩
  · exact hmin _ hlt ((hB _).mpr ⟨hk.1 _ hbK _ hlt,u,hu,
      fun j hj => (hpre j hj).trans (he j hj),rfl⟩)

end InvariantsUniversality.Chapter6.InternalJ
