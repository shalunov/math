import IU321Ordinary

/-! Exact finite-meet column slices for ordinary §3.2.3.
The public canonical classifier and its preceding proof are unchanged. -/

open Set Function
namespace IU323Ordinary
noncomputable section
open Classical

variable {Tag : Type} {A : CE.Shape Tag} {Q : Type}

def Ambiguous (q : A.E → Q) (trace : CE.C → Q) : Set CE.C :=
  {r | ∃ a b, a ≠ b ∧ q a = trace r ∧ q b = trace r}

def Slice (q : A.E → Q) (trace : CE.C → Q) :=
  {x : CE.X A // ∀ r, q (x.col r) = trace r}

theorem x_ext {x y : CE.X A} (h : x.col = y.col) : x = y := by
  cases x
  cases y
  cases h
  rfl

def marker (x : CE.X A) (a : A.E) : CE.C :=
  if h : ∃ r, x.col r = a then h.choose else fun _ => false

theorem marker_col (x : CE.X A) {a : A.E} (h : ∃ r, x.col r = a) :
    x.col (marker x a) = a := by
  unfold marker
  rw [dite_eq_left h]
  exact h.choose_spec

def marks (x : CE.X A) : Set CE.C := range (marker x)

theorem marks_finite (x : CE.X A) : (marks x).Finite := finite_range _

theorem finite_slice {q : A.E → Q} {v : CE.C → Q} (h : (Ambiguous q v).Finite) :
    Finite (Slice q v) := by
  let _ : Finite ↑(Ambiguous q v) := h.to_subtype
  refine Finite.of_injective (fun x : Slice q v => fun r : Ambiguous q v => x.val.col r.val) ?_
  intro x y eq
  apply Subtype.ext
  apply x_ext
  funext r
  by_cases hr : r ∈ Ambiguous q v
  · exact congrFun eq ⟨r,hr⟩
  · by_contra hn
    exact hr ⟨_,_,hn,x.property r,y.property r⟩

/-- Free bit choices in an infinite ambiguous set give continuum many
members of the same exact finite-meet color slice, keeping the old
witness for every originally occupied column. -/
theorem infinite_slice {q : A.E → Q} {v : CE.C → Q}
    (x : Slice q v) (h : (Ambiguous q v).Infinite) :
    ∃ g : CE.C ↪ Slice q v, ∀ z r, r ∈ marks x.val → (g z).val.col r = x.val.col r := by
  let d : ℕ ↪ ↑(Ambiguous q v \ marks x.val) :=
    Set.Infinite.natEmbedding (Ambiguous q v \ marks x.val) (h.sdiff (marks_finite x.val))
  let p : ℕ ↪ CE.C := ⟨fun n => (d n).val, fun _ _ eq => d.injective (Subtype.ext eq)⟩
  have hp (n : ℕ) : p n ∈ Ambiguous q v \ marks x.val := (d n).property
  choose a b hn ha hb using fun n => (hp n).1
  let w (z : CE.C) (r : CE.C) : A.E :=
    if hr : r ∈ range p then (if z hr.choose then a hr.choose else b hr.choose) else x.val.col r
  have hpoint (z : CE.C) (n : ℕ) : w z (p n) = if z n then a n else b n := by
    have hr : p n ∈ range p := mem_range_self n
    have same : hr.choose = n := p.injective hr.choose_spec
    unfold w
    rw [dite_eq_left hr,same]
  have keep (z r : CE.C) (hr : r ∈ marks x.val) : w z r = x.val.col r := by
    unfold w
    refine dite_eq_right ?_
    rintro ⟨n,hnr⟩
    exact (hp n).2 (hnr ▸ hr)
  have hw (z r : CE.C) : q (w z r) = v r := by
    by_cases hr : r ∈ range p
    · obtain ⟨n,rfl⟩ := hr
      rw [hpoint]
      split
      · exact ha n
      · exact hb n
    · unfold w
      simpa only [dite_eq_right hr] using x.property r
  let g (z : CE.C) : Slice q v := ⟨{
    col := w z
    countable := (x.val.countable.union (countable_range p)).mono (by
      intro r hr
      by_cases hpr : r ∈ range p
      · exact Or.inr hpr
      · exact Or.inl (by
          change w z r ≠ ⊥ at hr
          unfold w at hr
          rw [dite_eq_right hpr] at hr
          exact hr))
    generated := by
      intro P h₀ h₁ hM hC
      apply x.val.generated P h₀ h₁ hM
      intro r
      let a := x.val.col r
      have hm : x.val.col (marker x.val a) = a := marker_col _ ⟨r,rfl⟩
      change P a
      rw [← hm,← keep z _ (mem_range_self a)]
      exact hC _
  }, hw z⟩
  have hinj : Injective g := by
    intro z z' eq
    funext n
    have hcol := congrArg (fun H : Slice q v => H.val.col (p n)) eq
    change w z (p n) = w z' (p n) at hcol
    rw [hpoint,hpoint] at hcol
    cases hz : z n <;> cases hz' : z' n <;> simp [hz,hz',hn n,(hn n).symm] at hcol ⊢
  exact ⟨⟨g,hinj⟩,keep⟩


private def optionCode : Option CE.C → CE.C
  | none => fun _ => false
  | some a => fun
    | 0 => true
    | n+1 => a n

private theorem optionCode_inj : Injective optionCode := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y => have k := congrFun h 0; simp [optionCode] at k
  | some x =>
    cases y with
    | none => have k := congrFun h 0; simp [optionCode] at k
    | some y =>
      congr 1
      funext n
      exact congrFun h (n+1)

private def joinCode (f : ℕ → CE.C) : CE.C :=
  fun k => f k.unpair.1 k.unpair.2

private theorem joinCode_inj : Injective joinCode := by
  intro f g e
  funext i j
  have k := congrFun e (Nat.pair i j)
  simpa only [joinCode,Nat.unpair_pair] using k

private theorem exists_padded (s : CE.Small) : ∃ a : IU321.ENum, IU321.denote a = s := by
  cases s.val.eq_empty_or_nonempty with
  | inl h =>
    refine ⟨fun _ => none, Subtype.ext ?_⟩
    simp [IU321.denote,h]
  | inr h =>
    obtain ⟨w,hw⟩ := s.property.exists_eq_range h
    refine ⟨fun n => some (w n), Subtype.ext ?_⟩
    ext r
    simp [IU321.denote,hw,Set.mem_range]

def smallCode : CE.Small ↪ CE.C :=
  let e (s : CE.Small) := (exists_padded s).choose
  ⟨fun s => joinCode (optionCode ∘ e s), by
    intro s t h
    have a := joinCode_inj h
    have b : e s = e t := funext fun n => optionCode_inj (congrFun a n)
    exact ((exists_padded s).choose_spec.symm.trans (congrArg IU321.denote b)).trans
      (exists_padded t).choose_spec⟩

def tupleCode (n : ℕ) : (Fin n → CE.Small) ↪ CE.C :=
  ⟨fun s => joinCode (fun i => if h : i < n then smallCode (s ⟨i,h⟩) else fun _ => false), by
    intro s t h
    have q := joinCode_inj h
    funext i
    have k := congrFun q i.val
    exact smallCode.injective (by simpa [i.isLt] using k)⟩

theorem continuum_large : Nonempty (CE.C ≃ CE.Large) := by
  let sing : CE.C ↪ CE.Small :=
    ⟨fun r => ⟨{r},countable_singleton r⟩, fun a b he =>
      singleton_injective (congrArg Subtype.val he)⟩
  let pad : CE.Small ↪ CE.Large := ⟨CE.Padding.copy,CE.Padding.injective⟩
  let forget : CE.Large ↪ CE.Small := ⟨CE.forget, fun _ _ he =>
    Subtype.ext (congrArg (fun S : CE.Small => S.val) he)⟩
  exact (sing.trans pad).antisymm (forget.trans smallCode)


private def rowTuple (x : CE.X A) (i : Fin A.arity) : CE.Small :=
  ⟨x.row i,x.row_countable i⟩

private theorem x_eq_from_rows {x y : CE.X A} (h : x.row = y.row) : x = y := by
  apply x_ext
  funext r
  apply Subtype.ext
  rw [x.col_eq,y.col_eq,h]

private theorem common_marker_rows {x y z : CE.X A} (hx : Injective x.row)
    (hy : ∀ r ∈ marks x, y.col r = x.col r)
    (hz : ∀ r ∈ marks x, z.col r = x.col r)
    {i j : Fin A.arity} (he : y.row i = z.row j) : i = j := by
  apply hx
  ext r
  let a := x.col r
  have hm : x.col (marker x a) = x.col r := marker_col _ ⟨r,rfl⟩
  have hh := Set.ext_iff.mp he (marker x a)
  change (i ∈ (y.col (marker x a)).val ↔ j ∈ (z.col (marker x a)).val) at hh
  rw [hy _ (mem_range_self a),hz _ (mem_range_self a),hm] at hh
  exact hh

private theorem same_rows_heq {B : CE.Shape Tag} (he : A = B)
    {s : Fin A.arity → Set CE.C} {t : Fin B.arity → Set CE.C}
    (hs : ∀ i, (s i).Countable) (ht : ∀ j, (t j).Countable)
    (hA : CE.shape s = A.cols) (hB : CE.shape t = B.cols) (h : HEq s t) :
    HEq (CE.X.ofRows s hs hA) (CE.X.ofRows t ht hB) := by
  subst B
  obtain rfl := eq_of_heq h
  rfl

private theorem match_heq {A₀ B B' : CE.Shape Tag} (G : CE.System Tag)
    (x : CE.X A₀) (y : CE.X B) (z : CE.X B') (h : B = B') (e : HEq y z) :
    G.matchOn x y ↔ G.matchOn x z := by
  subst B'
  obtain rfl := eq_of_heq e
  rfl

private theorem match_reify {n : ℕ} {t : Tag} {s : Fin n → CE.Small}
    (G : CE.System Tag) (x : CE.X A)
    (z : CE.X (CE.tagged t (fun i => (s i).val)))
    (h : G.matchOn x z) : G.matchOn x (CE.input t (rowTuple z)) := by
  have hs : CE.tagged t (fun i => (s i).val) =
      CE.tagged t (fun i => (rowTuple z i).val) :=
    (CE.shape_tag (t := t) (s := rowTuple z) (s' := s) z.shape_eq).symm
  have he : HEq (CE.X.ofRows z.row z.row_countable z.shape_eq)
      (CE.input t (rowTuple z)) := same_rows_heq hs z.row_countable
      (fun i => (rowTuple z i).property) z.shape_eq rfl HEq.rfl
  exact (match_heq G x z _ hs ((heq_of_eq (CE.X.ofRows_row z).symm).trans he)).mp h

private theorem finite_iso {B : CE.Shape Tag} (X : CE.Obj A) (Y : CE.Obj B) :
    Finite (X.Iso Y) := by
  let _ : Finite X.Q := Finite.of_surjective X.q X.onto
  let _ : Finite Y.Q := Finite.of_surjective Y.q Y.onto
  exact Finite.of_injective (fun e : X.Iso Y => (e.e : X.Q → Y.Q))
    (fun _ _ h => CE.Obj.Iso.ext fun u => congrFun h u)


abbrev FixedShape (t : Tag) {n : ℕ} (s : Fin n ↪ CE.Small) := CE.tagged t (fun i => (s i).val)

abbrev TupleData (t : Tag) {n : ℕ} (s : Fin n ↪ CE.Small) :=
  CE.input t (s : Fin n → CE.Small)

private abbrev WitnessKey (G : CE.System Tag) (A : CE.Shape Tag) (t : Tag) (n : ℕ) :=
  Σ B : CE.Fixed t n, (G.M A).Iso (G.M B.val)

private def keyTrace {n : ℕ} {t : Tag} {G : CE.System Tag} (x : Fin n ↪ CE.Small)
    (k : WitnessKey G (FixedShape t x) t n) : CE.C → (G.M k.1.val).Q :=
  k.2.e ∘ (G.M (FixedShape t x)).q ∘ (TupleData t x).col

private abbrev KeySlice {n : ℕ} {t : Tag} {G : CE.System Tag} (x : Fin n ↪ CE.Small)
    (k : WitnessKey G (FixedShape t x) t n) := Slice (G.M k.1.val).q (keyTrace x k)

private def readKey {n : ℕ} {t : Tag} {G : CE.System Tag} {x : Fin n ↪ CE.Small}
    (k : WitnessKey G (FixedShape t x) t n) (z : KeySlice x k) (i : Fin n) : Set CE.C :=
  z.val.row (k.1.property.2.symm ▸ i)

private theorem readKey_cast {n : ℕ} {t : Tag} {G : CE.System Tag} {x : Fin n ↪ CE.Small}
    {k l : WitnessKey G (FixedShape t x) t n} (z : KeySlice x k) (h : k = l) :
    readKey l (h ▸ z) = readKey k z := by
  subst l
  rfl

private def tupleAmbiguous {n : ℕ} (G : CE.System Tag) (t : Tag) (x : Fin n ↪ CE.Small) :=
  Ambiguous (G.M (FixedShape t x)).q ((G.M (FixedShape t x)).q ∘ (TupleData t x).col)

private theorem fiber_finite_of_ambiguous_finite {n : ℕ} {Y : Type*}
    (G : CE.System Tag) (t : Tag) (f : (Fin n ↪ CE.Small) → Y) (y : Y)
    (hc : ∀ x z, f x = f z ↔ G.matchOn (TupleData t x) (TupleData t z))
    (hf : ∀ s, f s = y → (tupleAmbiguous G t s).Finite) :
    ({s | f s = y} : Set (Fin n ↪ CE.Small)).Finite := by
  let F := {s | f s = y}
  by_cases hh : F.Nonempty
  · let x : F := ⟨hh.choose,hh.choose_spec⟩
    let K := WitnessKey G (FixedShape t x.val) t n
    let _ (B : CE.Fixed t n) : Finite ((G.M (FixedShape t x.val)).Iso (G.M B.val)) :=
      finite_iso _ _
    let _ : Finite K := inferInstance
    have mat (z : F) : G.matchOn (TupleData t x.val) (TupleData t z.val) :=
      (hc _ _).mp (x.property.trans z.property.symm)
    let key (z : F) : K := ⟨⟨FixedShape t z.val,rfl,rfl⟩,(mat z).choose⟩
    have trace (z : F) : (G.M (FixedShape t z.val)).q ∘ (TupleData t z.val).col =
        keyTrace x.val (key z) := (mat z).choose_spec.2
    let repr (z : F) : KeySlice x.val (key z) :=
      ⟨TupleData t z.val,fun r => congrFun (trace z) r⟩
    let D (k : K) := {z : F // key z = k}
    have hfib (k : K) : Finite (D k) := by
      by_cases ne : Nonempty (D k)
      · let z := ne.some
        have hSlice : (Ambiguous (G.M k.1.val).q (keyTrace x.val k)).Finite := by
          rw [← z.property]
          change (Ambiguous (G.M (FixedShape t z.val.val)).q (keyTrace x.val (key z.val))).Finite
          rw [← trace z.val]
          exact hf _ z.val.property
        let _ : Finite (KeySlice x.val k) := finite_slice hSlice
        let cv (a : D k) : KeySlice x.val k := a.property ▸ repr a.val
        have rc (a : D k) : readKey k (cv a) = fun i => (a.val.val i).val :=
          readKey_cast (repr a.val) a.property
        refine Finite.of_injective cv ?_
        intro a b eq
        have hr := (rc a).symm.trans ((congrArg (readKey k) eq).trans (rc b))
        exact Subtype.ext (Subtype.ext (Embedding.ext fun i => Subtype.ext (congrFun hr i)))
      · let _ : IsEmpty (D k) := not_nonempty_iff.mp ne
        infer_instance
    let _ (k : K) : Finite (D k) := hfib k
    let _ : Finite F := Finite.of_injective (fun z : F => (⟨key z,⟨z,rfl⟩⟩ : Σ k, D k))
      (fun _ _ he => congrArg (fun p : Σ k, D k => p.2.val) he)
    exact Set.toFinite F
  · change F.Finite
    rw [Set.not_nonempty_iff_eq_empty.mp hh]
    exact Set.finite_empty


/-- The literal ordinary alternatives. In ZFC the two infinite alternatives
are equipotent, but both carriers are retained in the statement. -/
def Alternatives (S : Type*) : Prop :=
  Finite S ∨ Nonempty (S ≃ CE.C) ∨ Nonempty (S ≃ CE.Large)

def Outcome (S : Type*) : Prop := Alternatives S ∧ ¬ Nonempty (S ≃ ℕ)

theorem cantor_not_nat : ¬ Nonempty (CE.C ≃ ℕ) := by
  rintro ⟨e⟩
  apply cantor_injective (fun W : Set ℕ => e (fun i => decide (i ∈ W)))
  intro W Z hh
  ext i
  simpa using congrFun (e.injective hh) i

theorem excludes_countable {S : Type*} (h : Alternatives S) :
    ¬ Nonempty (S ≃ ℕ) := by
  rintro ⟨e⟩
  rcases h with hF | hI
  · let _ : Finite S := hF
    let _ : Finite ℕ := Finite.of_equiv S e
    exact Infinite.false (inferInstance : Infinite ℕ)
  · rcases hI with hC | hX
    · obtain ⟨c⟩ := hC
      exact cantor_not_nat ⟨c.symm.trans e⟩
    · obtain ⟨x⟩ := hX
      obtain ⟨c⟩ := continuum_large
      exact cantor_not_nat ⟨c.trans (x.symm.trans e)⟩

private def imageUpper {n : ℕ} {V : Type*} (p : (Fin n ↪ CE.Small) → V)
    (F : Set (Fin n ↪ CE.Small)) : ↥(p '' F) ↪ CE.C :=
  let read (v : p '' F) := v.property.choose
  ⟨fun v => tupleCode n (read v), by
    intro u v h
    have h' : read u = read v := Embedding.ext fun i =>
      congrFun ((tupleCode n).injective h) i
    exact Subtype.ext (u.property.choose_spec.2.symm.trans
      ((congrArg p h').trans v.property.choose_spec.2))⟩

/-- Forgetting order, or mapping a tuple into its actual copy, cannot
collapse the continuum of free lifts: their fixed markers separate
the original arguments. -/
theorem canonical_level_images {n : ℕ} {Y V : Type*}
    (G : CE.System Tag) (t : Tag) (f : (Fin n ↪ CE.Small) → Y) (y : Y)
    (hc : ∀ x z, f x = f z ↔ G.matchOn (TupleData t x) (TupleData t z))
    (p : (Fin n ↪ CE.Small) → V)
    (keepRange : ∀ x z, p x = p z → range x = range z) :
    Outcome ↥(p '' {s | f s = y}) := by
  suffices ho : Alternatives ↥(p '' {s | f s = y}) from ⟨ho,excludes_countable ho⟩
  · by_cases hv : ∃ x, f x = y ∧ (tupleAmbiguous G t x).Infinite
    · rcases hv with ⟨x,hx,hi⟩
      let x₀ := TupleData t x
      let x₁ : Slice (G.M (FixedShape t x)).q
          ((G.M (FixedShape t x)).q ∘ x₀.col) := ⟨x₀,fun _ => rfl⟩
      obtain ⟨g,hg⟩ := infinite_slice x₁ hi
      have hx₀ : Injective x₀.row := fun _ _ he => x.injective (Subtype.ext he)
      let tuple (r : CE.C) : Fin n ↪ CE.Small :=
        ⟨rowTuple (g r).val,
          fun i j e => common_marker_rows hx₀ (hg r) (hg r) (congrArg Subtype.val e)⟩
      have same (r : CE.C) : f (tuple r) = y := by
        have hm : G.matchOn x₀ (g r).val :=
          ⟨CE.Obj.Iso.id _, G.id _, funext fun i => (g r).property i⟩
        have hr : G.matchOn x₀ (TupleData t (tuple r)) := match_reify G x₀ (g r).val hm
        exact ((hc x (tuple r)).mpr hr).symm.trans hx
      let draw : CE.C ↪ ↥(p '' {s | f s = y}) :=
        ⟨fun r => ⟨p (tuple r),⟨tuple r,same r,rfl⟩⟩, by
          intro r s eq
          have hh := keepRange (tuple r) (tuple s) (congrArg Subtype.val eq)
          apply g.injective
          apply Subtype.ext
          apply x_eq_from_rows
          funext i
          have hi : (tuple r) i ∈ range (tuple s) :=
            hh ▸ mem_range_self i
          obtain ⟨j,hj⟩ := hi
          have hr : (g s).val.row j = (g r).val.row i := congrArg Subtype.val hj
          have hji := common_marker_rows hx₀ (hg s) (hg r) hr
          exact hji ▸ hr.symm⟩
      exact Or.inr (Or.inl ((imageUpper p {s | f s = y}).antisymm draw))
    · have ha (x) (hx : f x = y) : (tupleAmbiguous G t x).Finite := by
        by_contra he
        exact hv ⟨x,hx,he⟩
      exact Or.inl (((fiber_finite_of_ambiguous_finite G t f y hc ha).image p).to_subtype)


private theorem copyTuple_injective {n : ℕ} (e : CE.Small ↪ CE.Large) :
    Injective (fun s : Fin n ↪ CE.Small => s.trans e) :=
  fun _ _ h => Embedding.ext fun i => e.injective (congrArg (fun s : Fin n ↪ CE.Large => s i) h)

private theorem copyRanges_reflect {n : ℕ} (e : CE.Small ↪ CE.Large) {s t : Fin n ↪ CE.Small}
    (h : range (s.trans e) = range (t.trans e)) : range s = range t := by
  apply Set.image_injective.mpr e.injective
  change range (e ∘ s) = range (e ∘ t) at h
  rwa [range_comp,range_comp] at h

/-- The actual ordered and unordered levels, both pulled back to the
domain of the copy and computed on its literal image. -/
def FourLevels {n : ℕ} (e : CE.Small ↪ CE.Large) (L : Set (Fin n ↪ CE.Small)) : Prop :=
  Outcome L ∧
  Outcome ↑((fun s : Fin n ↪ CE.Small => s.trans e) '' L) ∧
  Outcome ↑((fun s : Fin n ↪ CE.Small => range s) '' L) ∧
  Outcome ↑((fun s : Fin n ↪ CE.Small => range (s.trans e)) '' L)

theorem canonical_four_levels {n : ℕ} {Y : Type*}
    (G : CE.System Tag) (t : Tag) (e : CE.Small ↪ CE.Large)
    (f : (Fin n ↪ CE.Small) → Y) (y : Y)
    (hc : ∀ x z, f x = f z ↔ G.matchOn (TupleData t x) (TupleData t z)) :
    FourLevels e {s | f s = y} := by
  refine ⟨?_,?_,?_,?_⟩
  · have hp : ∀ (x z : Fin n ↪ CE.Small), id x = id z → range x = range z :=
      fun _ _ h => congrArg (fun s : Fin n ↪ CE.Small => range s) h
    simpa using canonical_level_images G t f y hc id hp
  · exact canonical_level_images G t f y hc (fun s => s.trans e) fun _ _ he =>
      congrArg (fun s : Fin n ↪ CE.Small => range s) (copyTuple_injective e he)
  · exact canonical_level_images G t f y hc (fun s => range s) fun _ _ he => he
  · exact canonical_level_images G t f y hc (fun s => range (s.trans e)) fun _ _ he =>
      copyRanges_reflect e he

/-- Corollary 3.2.3, ordinary ZFC. All prescribed maps use the one
actual §3.2.1 copy and the printed mixed-equality hypothesis only. -/
theorem printed_3_2_3_ordinary {Y : Type*} [Countable Tag] (arity : Tag → ℕ)
    (f : ∀ t, (Fin (arity t) ↪ CE.Large) → Y) (hf : IU321.MixedBorel arity f) :
    ∃ e : CE.Small ↪ CE.Large, CE.IsCopy e ∧
      ∀ t y, FourLevels e {s | f t (s.trans e) = y} := by
  obtain ⟨e,he,G,hG⟩ := IU321Ordinary.printed_distinct_eqcanon_3_2_1_ZFC hf
  exact ⟨e,he,fun t y => canonical_four_levels G t e (fun s => f t (s.trans e)) y
    (fun a b => hG t t a b)⟩

/-- Actual unordered n-element sets, expressed by the range of an injective
tuple rather than by a chosen listing. -/
def Unordered (α : Type) (n : ℕ) := {S : Set α // ∃ u : Fin n ↪ α, range u = S}

def pack {α : Type} {n : ℕ} (u : Fin n ↪ α) : Unordered α n :=
  ⟨range u,u,rfl⟩

theorem printed_3_2_3_unordered_ordinary {Y : Type*} [Countable Tag] (arity : Tag → ℕ)
    (f : ∀ t, Unordered CE.Large (arity t) → Y)
    (hf : IU321.MixedBorel arity (fun t u => f t (pack u))) :
    ∃ e : CE.Small ↪ CE.Large, CE.IsCopy e ∧
      ∀ t y, FourLevels e {s | f t (pack (s.trans e)) = y} :=
  printed_3_2_3_ordinary arity (fun t u => f t (pack u)) hf

#print axioms finite_slice
#print axioms infinite_slice
#print axioms finite_iso
#print axioms fiber_finite_of_ambiguous_finite
#print axioms continuum_large
#print axioms canonical_four_levels
#print axioms printed_3_2_3_ordinary
#print axioms printed_3_2_3_unordered_ordinary

end
end IU323Ordinary
