import IU322CarrierBridge

/-! Four internal positions and their exact meet shapes. -/
open IU16410 IU823FO Set Function
open scoped Classical
noncomputable section
namespace IU322.Internal
universe u
variable (M : Model.{u})
set_option maxHeartbeats 1400000

theorem num_iff (n : ℕ) (a : M.obj) :
    M.mem a (num M n) ↔ ∃ i : ℕ, i < n ∧ a = num M i := by
  induction n with
  | zero =>
    exact iff_of_false (M.empty_spec _) (by rintro ⟨i,h,_⟩; omega)
  | succ n h =>
    change M.mem a (M.succ (num M n)) ↔ _
    rw [succ_mem,h]
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨n,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      rcases (show i < n ∨ i = n by omega) with l|rfl
      · exact .inl ⟨i,l,e⟩
      · exact .inr e

def pos (i : J) := num M (fourLabels i)

theorem pos_inj : Injective (pos M) := (num_inj M).comp fourLabels.injective

theorem mem_four (w : M.obj) : M.mem w (num M 4) ↔ ∃ i : J, w = pos M i := by
  rw [num_iff]
  constructor
  · rintro ⟨n,hn,rfl⟩
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨.inl 0,rfl⟩
    · exact ⟨.inl 1,rfl⟩
    · exact ⟨.inr 0,rfl⟩
    · exact ⟨.inr 1,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨fourLabels i,by rcases i with i|i <;> fin_cases i <;> decide,rfl⟩

theorem finite_graph {ι : Type*} [Finite ι] (d : M.obj) (idx : ι → M.obj)
    (e : ∀ w, M.mem w d ↔ ∃ i, w = idx i) (inj : Injective idx) (x : ι → M.obj) :
    ∃ t, IU311Internal.On M d t ∧ ∀ i, read M t (idx i) = x i := by
  obtain ⟨t,h⟩ := finite_set M _ (finite_range fun i => M.ordered (idx i) (x i))
  have k (i) : read M t (idx i) = x i := by
    apply pick_spec (p:=M.atPair t (idx i)) ((h _).mpr ⟨i,rfl⟩)
    intro a ha
    obtain ⟨j,r⟩ := (h _).mp ha
    obtain ⟨q,r'⟩ := (ord_iff M _ _ _ _).mp r
    exact r'.symm.trans (congrArg x (inj q))
  refine ⟨t,fun z => (h z).trans ⟨?_,?_⟩,k⟩
  · rintro ⟨i,rfl⟩
    exact ⟨idx i,(e _).mpr ⟨i,rfl⟩,by rw [k]⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨i,rfl⟩ := (e _).mp hw
    exact ⟨i,by rw [k]⟩

theorem internal_finite (S : Set M.obj) (hs : S.Finite) :
    ∃ a, IU311Internal.Small M a ∧ ∀ w, M.mem w a ↔ w ∈ S := by
  obtain ⟨a,h⟩ := finite_set M S hs
  let : Finite S := hs
  obtain ⟨n,⟨f⟩⟩ := Finite.exists_equiv_fin S
  have e (w) : M.mem w a ↔ ∃ i : S, w = i.1 :=
    (h _).trans ⟨fun hw => ⟨⟨w,hw⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.2⟩
  obtain ⟨g,onG,k⟩ := finite_graph M a Subtype.val e Subtype.val_injective
    (fun i => num M (f i).val)
  refine ⟨a,⟨⟨_,num_mem M n⟩,g,onG,?_,?_⟩,h⟩
  · intro x y hx hy eq
    obtain ⟨i,rfl⟩ := (e _).mp hx
    obtain ⟨j,rfl⟩ := (e _).mp hy
    rw [k,k] at eq
    exact congrArg Subtype.val (f.injective (Fin.ext (num_inj M eq)))
  · intro w hw
    obtain ⟨i,rfl⟩ := (e _).mp hw
    rw [k]
    exact (num_iff M n _).mpr ⟨_,(f i).isLt,rfl⟩

def table4 (x : J → M.obj) := (finite_graph M _ _ (mem_four M) (pos_inj M) x).choose

theorem table_spec (x : J → M.obj) :
    IU311Internal.On M (num M 4) (table4 M x) ∧ ∀ i, read M (table4 M x) (pos M i) = x i :=
  (finite_graph M _ _ (mem_four M) (pos_inj M) x).choose_spec

theorem table_vector {x : J → M.obj} (hx : ∀ i, Small M (x i)) :
    IU311Internal.Vector M (num M 4) (table4 M x) := by
  refine ⟨(table_spec M x).1,fun i hi => ?_⟩
  obtain ⟨j,rfl⟩ := (mem_four M _).mp hi
  rw [(table_spec M x).2]
  exact (roster_small M _).mpr (hx j)

theorem table_act (e : M.obj) (x : J → M.obj) :
    IU311Internal.act M e (num M 4) (table4 M x) = table4 M (read M e ∘ x) := by
  obtain ⟨o,h⟩ := IU311Internal.act_spec (M:=M) e (num M 4) (table4 M x)
  apply IU311Internal.On.ext o (table_spec M _).1
  intro i hi
  rw [h _ hi]
  obtain ⟨j,rfl⟩ := (mem_four M _).mp hi
  rw [(table_spec M x).2,(table_spec M _).2]
  rfl

def trace4 (c : M.obj) : Set J := {i | M.mem (pos M i) c}

theorem trace_code (U : Set J) :
    trace4 M (finiteCode M fourLabels U) = U := by
  ext i
  simp [trace4,pos,code_mem,(num_inj M).eq_iff,fourLabels.injective.eq_iff]

theorem internal_shape {x : J → M.obj} (hx : ∀ i, Small M (x i)) (c : M.obj) :
    IU311Internal.Shape M (num M 4) (table4 M x) c ↔
      M.sub c (num M 4) ∧ trace4 M c ∈ closed M x := by
  constructor
  · rintro (rfl|⟨d,_,_,h⟩)
    · have e : trace4 M M.empty = ∅ := eq_empty_of_forall_notMem fun _ => M.empty_spec _
      rw [e]
      exact ⟨fun _ k => (M.empty_spec _ k).elim,fun _ z _ _ _ => z⟩
    · refine ⟨fun i hi => ((h i).mp hi).1,?_⟩
      let D := (fun w => {i | M.mem w (x i)}) '' {w | M.mem w d}
      have eq : trace4 M c = ⋂₀ D := by
        ext i
        change M.mem (pos M i) c ↔ _
        rw [h,and_iff_right ((mem_four M _).mpr ⟨i,rfl⟩),(table_spec M x).2]
        simp [D,sInter_image]
      rw [eq]
      apply closed_meets
      rintro _ ⟨w,_,rfl⟩
      exact fun _ _ _ _ k => k w
  · rintro ⟨sub,u⟩
    by_cases z : c = M.empty
    · exact .inl z
    have ne : (trace4 M c).Nonempty := by
      by_contra h
      apply z
      apply M.ext
      intro w
      refine iff_of_false (fun k => ?_) (M.empty_spec _)
      obtain ⟨i,rfl⟩ := (mem_four M _).mp (sub w k)
      exact h ⟨i,k⟩
    have seps (j : ↥((trace4 M c)ᶜ)) :
        ∃ w, (∀ i ∈ trace4 M c, M.mem w (x i)) ∧ ¬ M.mem w (x j) := by
      by_contra! bad
      have h := u {U | trace4 M c ⊆ U → j.val ∈ U}
        (fun k => (ne.ne_empty (Set.eq_empty_of_subset_empty k)).elim)
        (fun _ => mem_univ _) (fun _ _ hi hj k =>
          ⟨hi (fun _ he => (k he).1),hj (fun _ he => (k he).2)⟩)
        (fun w k => bad w (fun _ hi => k hi))
      exact j.property (h Subset.rfl)
    choose w hw using seps
    obtain ⟨d,fin,k⟩ := internal_finite M _ (finite_range w)
    refine .inr ⟨d,fin,?_,fun a => ?_⟩
    · intro r hr
      obtain ⟨j,rfl⟩ := (k _).mp hr
      obtain ⟨i,hi⟩ := ne
      exact (hx i).1 _ ((hw j).1 i hi)
    · constructor
      · intro ha
        have ha' := sub _ ha
        refine ⟨ha',fun r hr => ?_⟩
        obtain ⟨i,rfl⟩ := (mem_four M _).mp ha'
        obtain ⟨j,rfl⟩ := (k _).mp hr
        rw [(table_spec M _).2]
        exact (hw j).1 i ha
      · rintro ⟨ha,h⟩
        obtain ⟨i,rfl⟩ := (mem_four M _).mp ha
        by_contra hn
        let j : ↥((trace4 M c)ᶜ) := ⟨i,hn⟩
        have b := h (w j) ((k _).mpr (mem_range_self j))
        rw [(table_spec M _).2] at b
        exact (hw j).2 b

theorem equal_shape {x y : J → M.obj} (hx : ∀ i, Small M (x i)) (hy : ∀ i, Small M (y i)) :
    IU311Internal.EqualShape M (num M 4) (table4 M x) (table4 M y) ↔
      closed M x = closed M y := by
  constructor
  · intro h
    ext U
    have k := h (finiteCode M fourLabels U)
    have sub : M.sub (finiteCode M fourLabels U) (num M 4) := by
      intro w hw
      obtain ⟨i,_,e⟩ := (code_mem M _ _ _).mp hw
      exact (mem_four M _).mpr ⟨i,e.symm⟩
    rwa [internal_shape M hx,internal_shape M hy,trace_code,and_iff_right sub,
      and_iff_right sub] at k
  · intro h c
    rw [internal_shape M hx,internal_shape M hy,h]

theorem copy_shapes {e l : M.obj} (h : IU311Internal.Copy M e l)
    (x : J → M.obj) (hx : ∀ i, Small M (x i)) :
    closed M (read M e ∘ x) = closed M x := by
  have hy (i) : Small M ((read M e ∘ x) i) :=
    (roster_small M _).mp (h.2.2.1 _ ((roster_small M _).mpr (hx i))).1
  have k := h.2.2.2.2 _ _ (num_mem M 4) (table_vector M hx)
  rw [table_act] at k
  exact ((equal_shape M hx hy).mp k).symm

end IU322.Internal
