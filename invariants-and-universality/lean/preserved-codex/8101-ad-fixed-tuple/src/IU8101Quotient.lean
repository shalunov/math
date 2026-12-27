import IU641FOData

/-! Internal products and the coordinate quotient in §8.10.1, lines 1515–1524.
The index set, varying carriers, equivalence graphs, points and classes
are objects of one membership model. No choice is needed for projection. -/
open IU16410 IU823FO
open IU641.FO (IsSeq pick_set seq_read seq_exists)
noncomputable section
namespace IU8101.FO
universe u
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

def On (M : Model.{u}) (I s : M.obj) :=
  ∀ z, M.mem z s ↔ ∃ i, M.mem i I ∧ z = M.ordered i (read M s i)

def tab (M : Model.{u}) (I : M.obj) (f : M.obj → M.obj) :=
  pick M.empty (fun s => ∀ z, M.mem z s ↔ ∃ i, M.mem i I ∧ z = M.ordered i (f i))

theorem tab_spec (I : M.obj) {f : M.obj → M.obj} (d : V (base M) f) :
    On M I (tab M I f) ∧ ∀ i, M.mem i I → read M (tab M I f) i = f i := by
  have e := pick_set M (replace I ((V.root M).ord d))
  change ∀ z, M.mem z (tab M I f) ↔ ∃ i, M.mem i I ∧ z = M.ordered i (f i) at e
  have k (i) (hi : M.mem i I) : read M (tab M I f) i = f i := by
    apply pick_spec (p:=M.atPair (tab M I f) i)
    · exact (e _).mpr ⟨i,hi,rfl⟩
    intro x hx
    obtain ⟨j,_,h⟩ := (e _).mp hx
    obtain ⟨rfl,hx'⟩ := op_inj (M:=M) h
    exact hx'
  refine ⟨fun z => (e z).trans ⟨?_,?_⟩,k⟩ <;>
    rintro ⟨i,hi,h⟩ <;> exact ⟨i,hi,by rw [k i hi] at * <;> assumption⟩

theorem On.ext {I s t : M.obj} (hs : On M I s) (ht : On M I t)
    (h : ∀ i, M.mem i I → read M s i = read M t i) : s = t := by
  apply M.ext
  intro z
  rw [hs,ht]
  exact ⟨fun ⟨i,a,e⟩ => ⟨i,a,e.trans (congrArg (M.ordered i) (h i a))⟩,
    fun ⟨i,a,e⟩ => ⟨i,a,e.trans (congrArg (M.ordered i) (h i a).symm)⟩⟩

theorem on_omega (M : Model.{u}) (s : M.obj) :
    On M M.omega s ↔ IsSeq (fun i : N M => read M s i.v) s := by
  constructor
  · intro h z
    exact (h z).trans ⟨fun ⟨i,a,e⟩ => ⟨⟨i,a⟩,e⟩,fun ⟨i,e⟩ => ⟨_,i.ok,e⟩⟩
  · intro h z
    exact (h z).trans ⟨fun ⟨i,e⟩ => ⟨_,i.ok,e⟩,fun ⟨i,a,e⟩ => ⟨⟨i,a⟩,e⟩⟩

def Part (M : Model.{u}) (X I : M.obj) :=
  pick M.empty fun P => ∀ s, M.mem s P ↔
    On M I s ∧ ∀ i, M.mem i I → M.mem (read M s i) (read M X i)

theorem mem_part (M : Model.{u}) (X I s : M.obj) :
    M.mem s (Part M X I) ↔ On M I s ∧
      ∀ i, M.mem i I → M.mem (read M s i) (read M X i) := by
  apply pick_set
  obtain ⟨R,hR⟩ := replace I ((V.const X).rd (V.root M))
  let T := M.sUnion (M.pair I (M.sUnion R))
  have d : D (base M) (fun t => On M I t ∧
      ∀ i, M.mem i I → M.mem (read M t i) (read M X i)) := by unfold On; fo
  obtain ⟨P,hP⟩ := sep (M.power (M.power (M.power T))) d
  refine ⟨P,fun t => (hP t).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (h.1 _).mp hz
  have ha : M.mem i T :=
    (M.union_spec _ _).mpr ⟨I,(M.pair_spec _ _ _).mpr (.inl rfl),hi⟩
  have hb : M.mem (read M t i) T :=
    (M.union_spec _ _).mpr ⟨M.sUnion R,(M.pair_spec _ _ _).mpr (.inr rfl),
      (M.union_spec _ _).mpr ⟨_,(hR _).mpr ⟨i,hi,rfl⟩,h.2 i hi⟩⟩
  apply (M.power_spec _ _).mpr
  intro v hv
  rcases (M.pair_spec _ _ _).mp hv with rfl|rfl <;>
    apply (M.power_spec _ _).mpr <;> intro w hw <;>
    rcases (M.pair_spec _ _ _).mp hw with rfl|rfl <;> assumption

def EqRel (M : Model.{u}) (X E : M.obj) :=
  (∀ x, M.mem x X → M.atPair E x x) ∧
  (∀ x y, M.mem x X → M.mem y X → M.atPair E x y → M.atPair E y x) ∧
  (∀ x y z, M.mem x X → M.mem y X → M.mem z X →
    M.atPair E x y → M.atPair E y z → M.atPair E x z)

def Family (M : Model.{u}) (X E : M.obj) :=
  On M M.omega X ∧ On M M.omega E ∧
    ∀ i, M.mem i M.omega → EqRel M (read M X i) (read M E i)

def fiber (M : Model.{u}) (X E x : M.obj) :=
  pick M.empty (fun c => ∀ y, M.mem y c ↔ M.mem y X ∧ M.atPair E x y)

theorem fiberV {X E x : Γ → M.obj} (hX : V A X) (hE : V A E) (hx : V A x) :
    V A (fun a => fiber M (X a) (E a) (x a)) := by
  unfold fiber Sets.atPair
  apply V.pick (V.const _)
  fo

theorem mem_fiber (M : Model.{u}) (X E x y : M.obj) :
    M.mem y (fiber M X E x) ↔ M.mem y X ∧ M.atPair E x y :=
  pick_set M (sep X (((V.const x).ord (V.root M)).mem (V.const E))) y

theorem fiber_eq {X E x y : M.obj} (e : EqRel M X E) (hx : M.mem x X) (hy : M.mem y X) :
    fiber M X E x = fiber M X E y ↔ M.atPair E x y := by
  constructor
  · intro h
    have k := (mem_fiber M X E y y).mpr ⟨hy,e.1 _ hy⟩
    rw [← h] at k
    exact ((mem_fiber _ _ _ _ _).mp k).2
  · intro h
    apply M.ext
    intro z
    rw [mem_fiber,mem_fiber]
    exact ⟨fun ⟨hz,k⟩ => ⟨hz,e.2.2 y x z hy hx hz (e.2.1 x y hx hy h) k⟩,
      fun ⟨hz,k⟩ => ⟨hz,e.2.2 x y z hx hy hz h k⟩⟩

def classes (M : Model.{u}) (X E : M.obj) :=
  pick M.empty (fun C => ∀ c, M.mem c C ↔ ∃ x, M.mem x X ∧ c = fiber M X E x)

theorem classesV {X E : Γ → M.obj} (hX : V A X) (hE : V A E) :
    V A (fun a => classes M (X a) (E a)) := by
  unfold classes
  apply V.pick (V.const _)
  repeat' first | with_reducible apply fiberV | fo1

theorem mem_classes (M : Model.{u}) (X E c : M.obj) :
    M.mem c (classes M X E) ↔ ∃ x, M.mem x X ∧ c = fiber M X E x :=
  pick_set M (replace X (fiberV (V.const X) (V.const E) (V.root M))) c

def Q (M : Model.{u}) (X E I : M.obj) :=
  Part M (tab M I fun i => classes M (read M X i) (read M E i)) I

theorem mem_Q (M : Model.{u}) (X E I t : M.obj) :
    M.mem t (Q M X E I) ↔ On M I t ∧ ∀ i, M.mem i I →
      ∃ x, M.mem x (read M X i) ∧ read M t i = fiber M (read M X i) (read M E i) x := by
  have b := (tab_spec I (classesV ((V.const X).rd (V.root M)) ((V.const E).rd (V.root M)))).2
  unfold Q
  rw [mem_part]
  apply and_congr_right
  intro _
  constructor <;> intro h i hi <;> specialize h i hi
  · rwa [b i hi,mem_classes] at h
  · rwa [b i hi,mem_classes]

def q (M : Model.{u}) (X E I s : M.obj) :=
  tab M I fun i => fiber M (read M X i) (read M E i) (read M s i)

theorem q_spec (M : Model.{u}) (X E I s : M.obj) :
    On M I (q M X E I s) ∧ ∀ i, M.mem i I →
      read M (q M X E I s) i = fiber M (read M X i) (read M E i) (read M s i) :=
  tab_spec I (fiberV ((V.const X).rd (V.root M)) ((V.const E).rd (V.root M))
    ((V.const s).rd (V.root M)))

theorem qV {X E I s : Γ → M.obj} (hX : V A X) (hE : V A E)
    (hI : V A I) (hs : V A s) : V A (fun a => q M (X a) (E a) (I a) (s a)) := by
  unfold q tab
  apply V.pick (V.const _)
  repeat' first | with_reducible apply fiberV | fo1

theorem q_mem {X E I s : M.obj} (h : M.mem s (Part M X I)) :
    M.mem (q M X E I s) (Q M X E I) := by
  have b := q_spec M X E I s
  exact (mem_Q _ _ _ _ _).mpr ⟨b.1,fun i hi =>
    ⟨_,((mem_part _ _ _ _).mp h).2 i hi,b.2 i hi⟩⟩

theorem q_eq {X E I s t : M.obj} (e : Family M X E) (u : M.sub I M.omega)
    (a : M.mem s (Part M X I)) (b : M.mem t (Part M X I)) :
    q M X E I s = q M X E I t ↔
      ∀ i, M.mem i I → M.atPair (read M E i) (read M s i) (read M t i) := by
  have r := q_spec M X E I s
  have l := q_spec M X E I t
  have k (i) (hi : M.mem i I) := fiber_eq (e.2.2 i (u i hi))
    (((mem_part _ _ _ _).mp a).2 i hi) (((mem_part _ _ _ _).mp b).2 i hi)
  constructor
  · intro h i hi
    apply (k i hi).mp
    rw [← r.2 i hi, ← l.2 i hi,h]
  · intro h
    exact On.ext r.1 l.1 fun i hi =>
      (r.2 i hi).trans (((k i hi).mpr (h i hi)).trans (l.2 i hi).symm)

end IU8101.FO
