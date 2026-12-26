import IU921DensePatches
open Set Filter
open InvariantsUniversality.RowPermutation (Ω)

namespace InvariantsUniversality.TypicalConstantSelection

theorem follow {α : Type} {R : α → α → Prop} {P : α → Prop} {a : α} (ha : P a)
    (step : ∀ x, P x → ∃ y, P y ∧ R x y) :
    ∃ f : ℕ → α, f 0 = a ∧ (∀ i, P (f i)) ∧ ∀ i, R (f i) (f (i+1)) := by
  have h : ∀ x : Subtype P, ∃ y : Subtype P, R x.val y.val := by
    intro x
    obtain ⟨y,hy,hxy⟩ := step x.val x.property
    exact ⟨⟨y,hy⟩,hxy⟩
  choose next hn using h
  let f (i : ℕ) := Nat.rec (motive := fun _ => Subtype P) ⟨a,ha⟩ (fun _ => next) i
  exact ⟨fun i => (f i).val,rfl,fun i => (f i).property,fun i => hn (f i)⟩

theorem union_words {α : Type} [Inhabited α] (v : ℕ → List α)
    (step : ∀ i, v i <+: v (i+1)) (hl : ∀ i, i ≤ (v i).length) :
    ∃ w : ℕ → α, ∀ n, pref w (v n).length = v n := by
  have sub {i j : ℕ} (h : i ≤ j) : v i <+: v j := by
    induction h with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (step _)
  refine ⟨fun i => (v (i+1)).getD i default, fun n => ?_⟩
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hh : i < (v (i+1)).length := hl (i+1)
  rw [pget,List.getD_eq_getElem _ _ hh]
  rcases le_total (i+1) n with he | he
  · exact (sub he).getElem hh
  · exact ((sub he).getElem hi).symm

theorem grow {v : ℕ → Word} (h : ∀ i, (v (i+1)).length = (v i).length+1) :
    ∀ i, i ≤ (v i).length := by
  intro i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i hi => rw [h]; exact Nat.succ_le_succ hi

variable {T : Test} {y : Baire} {g : ℕ → Node}

theorem frequent_of_code (h : DenseCode T y g) :
    ∃ᶠ x in residual Ω, ∃ w, ∀ n, Pass T x y w n := by
  let child (i j : ℕ) := ∃ a, Extends (g i) a (g j)
  have ev : ∀ᶠ x in residual Ω, ∀ i, x ∈ cell (g i).1 →
      ∃ j, x ∈ cell (g j).1 ∧ child i j := by
    apply eventually_countable_forall.mpr
    intro i
    let V := ⋃ j ∈ {j | child i j}, cell (g j).1
    have ho : IsOpen V := isOpen_biUnion fun j _ => cell_open _
    have hd : Dense ((cell (g i).1)ᶜ ∪ V) := by
      apply dense_iff_inter_open.mpr
      rintro U hu ⟨x,hx⟩
      by_cases hs : x ∈ cell (g i).1
      · obtain ⟨t,⟨a,rfl⟩,_,ht⟩ := smaller_patch hu hx hs 0
        obtain ⟨j,hj⟩ := (h i).2 a
        obtain ⟨z,hz⟩ := cell_ne (g j).1
        exact ⟨z,ht (cell_sub hj.1 hz),Or.inr (mem_iUnion₂.mpr ⟨j,⟨a,hj⟩,hz⟩)⟩
      · exact ⟨x,hx,Or.inl hs⟩
    filter_upwards [residual_of_dense_open ((cell_closed _).isOpen_compl.union ho) hd]
      with x hx hx'
    obtain ⟨j,hj,hc⟩ := mem_iUnion₂.mp (hx.resolve_left (fun h' => h' hx'))
    exact ⟨j,hc,hj⟩
  have large : ∃ᶠ x in residual Ω, x ∈ cell (g 0).1 :=
    not_isMeagre_of_isOpen (cell_open _) (cell_ne _)
  apply (large.and_eventually ev).mono
  rintro x ⟨hx,he⟩
  obtain ⟨f,_,hf,hs⟩ := follow (R := child) (P := fun i => x ∈ cell (g i).1) hx he
  let v := fun n => (g (f n)).2
  have hv (n : ℕ) : v n <+: v (n+1) ∧ (v (n+1)).length = (v n).length+1 := by
    obtain ⟨_,ha⟩ := hs n
    exact ha.2
  have hl := grow (v := v) fun n => (hv n).2
  obtain ⟨w,hw⟩ := union_words v (fun n => (hv n).1) hl
  refine ⟨w,fun n => ?_⟩
  obtain ⟨le,check⟩ := (h (f n)).1
  have eq : pref (flat x) (g (f n)).1.length = (g (f n)).1 := hf n
  have e1 := congrArg (List.take n) eq
  have e2 := congrArg (List.take n) (hw n)
  rw [ptake _ ((hl n).trans le)] at e1
  rw [ptake _ (hl n)] at e2
  unfold Pass
  rw [e1,e2]
  exact check n (hl n)

end InvariantsUniversality.TypicalConstantSelection
