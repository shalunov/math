import IUGregoryActualCanonicalThreeColumnCopy

open Set Function
open InvariantsUniversality.GregoryFragment
open scoped Classical

namespace IU311FiniteSymbols

/-- A finite set's Boolean incidence on all finite Cantor cylinders. -/
def fits (w : List Bool) (x : Cantor) : Prop :=
  ∀ i : ℕ, i < w.length → x i = (w[i]?).getD false

def stemBits (n : ℕ) (x : Cantor) : List Bool :=
  List.ofFn (fun i : Fin n => x i.val)

theorem fits_prefix (n : ℕ) (x y : Cantor) :
    fits (stemBits n x) y ↔ ∀ i : ℕ, i < n → y i = x i := by
  constructor
  · intro h i hi
    have hw : i < (stemBits n x).length := by simpa [stemBits] using hi
    simpa [stemBits, hi] using h i hw
  · intro h i hi
    have h' : i < n := by simpa [stemBits] using hi
    simpa [stemBits, h'] using h i h'

noncomputable def code (F : Finset Cantor) : Cantor :=
  fun n => match Encodable.decode (α := List Bool) n with
    | none => false
    | some w => decide (∃ y ∈ F, fits w y)

theorem code_at (F : Finset Cantor) (w : List Bool) :
    code F (Encodable.encode w) = true ↔ ∃ y ∈ F, fits w y := by
  simp [code, Encodable.encodek]

/-- One cylinder can distinguish any point from an entire finite roster. -/
theorem separating_prefix {F : Finset Cantor} {x : Cantor} (hx : x ∉ F) :
    ∃ n, ¬ ∃ y ∈ F, fits (stemBits n x) y := by
  classical
  let d (y : Cantor) := if h : ∃ i : ℕ, x i ≠ y i then Nat.find h else 0
  refine ⟨F.sup d + 1, ?_⟩
  rintro ⟨y,hy,fit⟩
  have ne : x ≠ y := fun e => hx (e ▸ hy)
  have he : ∃ i : ℕ, x i ≠ y i := Function.ne_iff.mp ne
  have dy : d y = Nat.find he := by simp [d,he]
  have bd : d y ≤ F.sup d := Finset.le_sup hy
  have hit := (fits_prefix _ _ _).mp fit (d y) (Nat.lt_succ_of_le bd)
  rw [dy] at hit
  exact (Nat.find_spec he) hit.symm

theorem code_injective : Injective code := by
  classical
  have dom {F G : Finset Cantor} (e : code F = code G) : F ⊆ G := by
    intro x hx
    by_contra ng
    obtain ⟨n, sep⟩ := separating_prefix ng
    have hit : code F (Encodable.encode (stemBits n x)) = true :=
      (code_at _ _).mpr ⟨x,hx,(fits_prefix _ _ _).mpr fun _ _ => rfl⟩
    rw [e] at hit
    exact sep ((code_at _ _).mp hit)
  intro F G e
  exact Finset.Subset.antisymm (dom e) (dom e.symm)

def block {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (F : Finset Cantor) : Set Cantor := range (fun m : ℕ => B.point m (code F))

theorem placement_injective {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) :
    Injective (fun p : ℕ × Finset Cantor => B.point p.1 (code p.2)) := by
  intro p q h
  have e : (p.1,code p.2) = (q.1,code q.2) := B.independent h
  exact Prod.ext (Prod.mk.inj e).1 (code_injective (Prod.mk.inj e).2)

theorem block_infinite {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) (F : Finset Cantor) :
    (block B F).Infinite := by
  apply Set.infinite_range_of_injective
  intro i j h
  have eq : ((i,F) : ℕ × Finset Cantor) = (j,F) := placement_injective B h
  exact (Prod.mk.inj eq).1

theorem block_disjoint {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    {F G : Finset Cantor} (ne : F ≠ G) : Disjoint (block B F) (block B G) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i,rfl⟩ ⟨j,h⟩
  have eq : ((i,F) : ℕ × Finset Cantor) = (j,G) := placement_injective B h.symm
  exact ne (Prod.mk.inj eq).2

def stock {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (S : Set Cantor) : Set Cantor :=
  {y | ∃ F : Finset Cantor, (↑F : Set Cantor) ⊆ S ∧ y ∈ block B F}

theorem stock_inter {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (S T : Set Cantor) : stock B (S ∩ T) = stock B S ∩ stock B T := by
  ext y
  constructor
  · rintro ⟨F,h,hy⟩
    exact ⟨⟨F,(fun _ z => (h z).1),hy⟩,⟨F,(fun _ z => (h z).2),hy⟩⟩
  · rintro ⟨⟨F,hF,hyF⟩,⟨G,hG,hyG⟩⟩
    have eq : F = G := by
      by_contra ne
      exact (Set.disjoint_left.mp (block_disjoint B ne)) hyF hyG
    subst G
    exact ⟨F,(fun _ z => ⟨hF z,hG z⟩),hyF⟩

theorem stock_subset_iff {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (S T : Set Cantor) : stock B S ⊆ stock B T ↔ S ⊆ T := by
  classical
  constructor
  · intro h x hx
    have hy : B.point 0 (code {x}) ∈ stock B S :=
      ⟨{x}, (by intro a ha; simpa using ((Finset.mem_singleton.mp ha).symm ▸ hx)), ⟨0,rfl⟩⟩
    obtain ⟨G,hG,hyG⟩ := h hy
    have eq : ({x} : Finset Cantor) = G := by
      by_contra ne
      exact (Set.disjoint_left.mp (block_disjoint B ne)) ⟨0,rfl⟩ hyG
    subst G
    exact hG (Finset.mem_singleton_self x)
  · intro h y
    rintro ⟨F,hF,hy⟩
    exact ⟨F,hF.trans h,hy⟩

end IU311FiniteSymbols

#print axioms IU311FiniteSymbols.code_injective
#print axioms IU311FiniteSymbols.block_infinite
#print axioms IU311FiniteSymbols.stock_inter
#print axioms IU311FiniteSymbols.stock_subset_iff

namespace IU311FiniteSymbols

abbrev Padded := ℕ → Option Cantor

scoped instance paddedSpace : MeasurableSpace (Option Cantor) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0} Cantor) inferInstance

def denote (q : Padded) : Set Cantor := {x | ∃ i : ℕ, q i = some x}

noncomputable def collect (q : Padded) : List ℕ → Finset Cantor
  | [] => ∅
  | i :: rest =>
    match q i with
    | none => collect q rest
    | some x => insert x (collect q rest)

theorem mem_collect (q : Padded) (l : List ℕ) (x : Cantor) :
    x ∈ collect q l ↔ ∃ i ∈ l, q i = some x := by
  induction l with
  | nil => simp [collect]
  | cons i l ih =>
      cases h : q i <;> simp [collect,h,ih,eq_comm]

theorem collect_exact (q : Padded) (F : Finset Cantor)
    (hF : (↑F : Set Cantor) ⊆ denote q) :
    ∃ l, collect q l = F := by
  induction F using Finset.induction_on with
  | empty => exact ⟨[], rfl⟩
  | @insert x F hnot ih =>
      obtain ⟨l, hl⟩ := ih (fun z hz => hF (Finset.mem_insert_of_mem hz))
      obtain ⟨i, hi⟩ := hF (Finset.mem_insert_self x F)
      exact ⟨i :: l, by simp [collect,hi,hl]⟩

def decodeList (n : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) n).getD []

noncomputable def lifted {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (q : Padded) : Padded :=
  fun i => some (B.point (Nat.unpair i).1 (code (collect q (decodeList (Nat.unpair i).2))))

theorem denote_lifted {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) (q : Padded) :
    denote (lifted B q) = stock B (denote q) := by
  ext y
  constructor
  · rintro ⟨i, hi⟩
    have e : B.point (Nat.unpair i).1 (code (collect q (decodeList (Nat.unpair i).2))) = y :=
      Option.some.inj hi
    refine ⟨collect q (decodeList (Nat.unpair i).2), ?_, (⟨(Nat.unpair i).1,e⟩ : y ∈ block B _)⟩
    intro x hx
    obtain ⟨j,_,hj⟩ := (mem_collect _ _ _).mp hx
    exact ⟨j,hj⟩
  · rintro ⟨F,hF,⟨m,rfl⟩⟩
    obtain ⟨l,hl⟩ := collect_exact q F hF
    refine ⟨Nat.pair m (Encodable.encode l),?_⟩
    simp [lifted,decodeList,Nat.unpair_pair,hl]

theorem measurable_fits (w : List Bool) : MeasurableSet {x : Cantor | fits w x} := by
  have e : {x : Cantor | fits w x} =
      ⋂ i : Fin w.length, {x : Cantor | x i.val = (w[i.val]?).getD false} := by
    ext x
    rw [mem_iInter]
    change fits w x ↔ ∀ i : Fin w.length, x i.val = (w[i.val]?).getD false
    exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i,hi⟩⟩
  rw [e]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_singleton _).preimage (measurable_pi_apply i.val)

def test (w : List Bool) : Set (Option Cantor) := {o | ∃ x, o = some x ∧ fits w x}

theorem measurable_test (w : List Bool) : MeasurableSet (test w) := by
  refine ⟨Sum.inl '' {x : Cantor | fits w x}, (measurable_fits w).inl_image, ?_⟩
  ext z
  cases z <;> simp [test]

theorem measurable_collect_hits (w : List Bool) (l : List ℕ) :
    MeasurableSet {q : Padded | ∃ y ∈ collect q l, fits w y} := by
  have e : {q : Padded | ∃ y ∈ collect q l, fits w y} =
      ⋃ i : {i : ℕ // i ∈ l}, (fun q : Padded => q i.val) ⁻¹' test w := by
    ext q
    constructor
    · rintro ⟨y,hy,hw⟩
      obtain ⟨i,hi,eq⟩ := (mem_collect _ _ _).mp hy
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,y,eq,hw⟩
    · intro h
      obtain ⟨i,y,eq,hw⟩ := mem_iUnion.mp h
      exact ⟨y,(mem_collect _ _ _).mpr ⟨i.val,i.property,eq⟩,hw⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => (measurable_test w).preimage (measurable_pi_apply i.val)

theorem measurable_code_collect (l : List ℕ) : Measurable (fun q : Padded => code (collect q l)) := by
  refine measurable_pi_iff.mpr fun n => ?_
  change Measurable (fun q : Padded => code (collect q l) n)
  unfold code
  cases h : Encodable.decode (α := List Bool) n with
  | none => exact measurable_const
  | some w =>
    change Measurable (fun q : Padded => decide (∃ y ∈ collect q l, fits w y))
    have hm : Measurable (fun q : Padded => if ∃ y ∈ collect q l, fits w y then true else false) :=
      Measurable.ite (measurable_collect_hits w l) measurable_const measurable_const
    convert hm using 1
    funext q
    by_cases hq : ∃ y ∈ collect q l, fits w y <;> simp [hq]

theorem measurable_some : Measurable (some : Cantor → Option Cantor) := by
  apply measurable_comap_iff.mpr
  simpa [Function.comp_def] using (measurable_inl : Measurable (Sum.inl : Cantor → Cantor ⊕ PUnit))

theorem measurable_lifted {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) :
    Measurable (lifted B) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact measurable_some.comp ((B.continuous_slice (Nat.unpair i).1).measurable.comp
    (measurable_code_collect (decodeList (Nat.unpair i).2)))

theorem placement_mem_stock {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (S : Set Cantor) (m : ℕ) (F : Finset Cantor) :
    B.point m (code F) ∈ stock B S ↔ (↑F : Set Cantor) ⊆ S := by
  constructor
  · rintro ⟨G,hG,⟨k,he⟩⟩
    have eq : ((k,G) : ℕ × Finset Cantor) = (m,F) := placement_injective B he
    exact (Prod.mk.inj eq).2 ▸ hG
  · intro h
    exact ⟨F,h,⟨m,rfl⟩⟩

def pointColumn {α : Type*} (S : α → Set Cantor) (x : Cantor) : Set α :=
  {a | x ∈ S a}

def meetColumn {α : Type*} (S : α → Set Cantor) (F : Finset Cantor) : Set α :=
  {a | (↑F : Set Cantor) ⊆ S a}

/-- The finite-meet columns, not just pairwise inclusion, appear on the same bank. -/
theorem stock_columns {α : Type*} {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (S : α → Set Cantor) :
    insert ∅ (range (pointColumn (stock B ∘ S))) = insert ∅ (range (meetColumn S)) := by
  ext A
  simp only [Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro (rfl | ⟨y,rfl⟩)
    · exact Or.inl rfl
    · by_cases h : ∃ m F, B.point m (code F) = y
      · obtain ⟨m,F,rfl⟩ := h
        exact Or.inr ⟨F, Set.ext fun a => (placement_mem_stock B (S a) m F).symm⟩
      · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun a v => h ?_)
        obtain ⟨F,_,m,r⟩ := v
        exact ⟨m,F,r⟩
  · rintro (rfl | ⟨F,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨B.point 0 (code F), Set.ext fun a => placement_mem_stock B (S a) 0 F⟩

end IU311FiniteSymbols

#print axioms IU311FiniteSymbols.denote_lifted
#print axioms IU311FiniteSymbols.measurable_lifted
#print axioms IU311FiniteSymbols.stock_columns

namespace IU311FiniteSymbols

theorem denote_countable (q : Padded) : (denote q).Countable :=
  (countable_range q).preimage (f := some) (fun _ _ h => Option.some.inj h)

theorem exists_denote {S : Set Cantor} (hS : S.Countable) :
    ∃ q : Padded, denote q = S := by
  let inst : Encodable S := hS.toEncodable
  let q : Padded := fun i => (Encodable.decode (α := S) i).map Subtype.val
  refine ⟨q, Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨i,hi⟩
    cases e : Encodable.decode (α := S) i with
    | none => simp [q,e] at hi
    | some z =>
      have eq : z.val = x := by simpa [q,e] using hi
      exact eq ▸ z.property
  · intro hx
    exact ⟨Encodable.encode (⟨x,hx⟩ : S), by simp [q]⟩

theorem stock_countable {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    {S : Set Cantor} (hS : S.Countable) : (stock B S).Countable := by
  obtain ⟨q, rfl⟩ := exists_denote hS
  rw [← denote_lifted]
  exact denote_countable _

theorem stock_infinite {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (S : Set Cantor) : (stock B S).Infinite :=
  (block_infinite B ∅).mono (fun _ h => ⟨∅,by simp,h⟩)

abbrev Xh := {S : Set Cantor // S.Countable}
abbrev X := {S : Set Cantor // S.Countable ∧ S.Infinite}

noncomputable def embedding {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) : Xh ↪ X where
  toFun S := ⟨stock B S.val, stock_countable B S.property, stock_infinite B S.val⟩
  inj' x y eq := by
    have h := congrArg Subtype.val eq
    exact Subtype.ext (Set.Subset.antisymm ((stock_subset_iff B _ _).mp h.le)
      ((stock_subset_iff B _ _).mp h.ge))

theorem meetColumn_insert {α : Type*} (S : α → Set Cantor) (F : Finset Cantor) (x : Cantor) :
    meetColumn S (insert x F) = pointColumn S x ∩ meetColumn S F := by
  classical
  ext a
  constructor
  · intro h
    change (↑(insert x F) : Set Cantor) ⊆ S a at h
    exact ⟨h (Finset.mem_insert_self x F), fun _ m => h (Finset.mem_insert_of_mem m)⟩
  · rintro ⟨hx,hF⟩ y hy
    rcases Finset.mem_insert.mp hy with rfl | hz
    · exact hx
    · exact hF hz

theorem meetColumn_union {α : Type*} (S : α → Set Cantor) (F G : Finset Cantor) :
    meetColumn S (F ∪ G) = meetColumn S F ∩ meetColumn S G := by
  classical
  ext a
  constructor
  · intro h
    exact ⟨fun _ m => h (Finset.mem_union_left _ m), fun _ m => h (Finset.mem_union_right _ m)⟩
  · rintro ⟨hF,hG⟩ y hy
    exact (Finset.mem_union.mp hy).elim (fun h => hF h) (fun h => hG h)

theorem stock_meet_cut {α : Type*} {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (S : α → Set Cantor) (G : Finset Cantor) :
    meetColumn (stock B ∘ S) G = ∅ ∨ ∃ F, meetColumn (stock B ∘ S) G = meetColumn S F := by
  classical
  induction G using Finset.induction_on with
  | empty => exact Or.inr ⟨∅, by ext a; simp [meetColumn]⟩
  | @insert y G hn ih =>
    have hcol := Set.ext_iff.mp (stock_columns B S) (pointColumn (stock B ∘ S) y)
    have hw : pointColumn (stock B ∘ S) y ∈ insert (∅ : Set α) (range (meetColumn S)) :=
      hcol.mp (Set.mem_insert_of_mem _ (mem_range_self y))
    rw [meetColumn_insert]
    rcases ih with h | ⟨F,h⟩
    · exact Or.inl (by rw [h,Set.inter_empty])
    · rw [h]
      rcases Set.mem_insert_iff.mp hw with hz | ⟨K,hz⟩
      · exact Or.inl (by rw [hz,Set.empty_inter])
      · exact Or.inr ⟨K ∪ F, by rw [meetColumn_union,hz]⟩

theorem stock_shape {α : Type*} {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (S : α → Set Cantor) :
    insert ∅ (range (meetColumn (stock B ∘ S))) = insert ∅ (range (meetColumn S)) := by
  classical
  ext A
  simp only [Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro (rfl | ⟨G,rfl⟩)
    · exact Or.inl rfl
    · rcases stock_meet_cut B S G with h|⟨F,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨F,h.symm⟩
  · rintro (rfl | ⟨F,rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨{B.point 0 (code F)}, Set.ext fun a => ?_⟩
      constructor
      · intro h
        exact (placement_mem_stock B (S a) 0 F).mp (h (Finset.mem_singleton_self _))
      · intro h y hy
        obtain rfl := Finset.mem_singleton.mp hy
        exact (placement_mem_stock B (S a) 0 F).mpr h

end IU311FiniteSymbols

#print axioms IU311FiniteSymbols.embedding
#print axioms IU311FiniteSymbols.stock_shape

namespace IU311FiniteSymbols

open InvariantsUniversality.GregoryCollapse

/-- The prefix tests remain on the concrete original dense-open bank. -/
theorem stock_good {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (S : Set Cantor) (j : ℕ) (p : CollapseCondition Cantor)
    (h : ∀ i : Fin p.width, p.read i ∈ stock B S) :
    IsOpen {z | actualArrayPrefixJoin p.width (p.read,z) ∈ U j} ∧
      Dense {z | actualArrayPrefixJoin p.width (p.read,z) ∈ U j} := by
  apply B.good j p
  intro i
  obtain ⟨F,_,m,hm⟩ := h i
  exact ⟨m,code F,hm⟩

/-- One same-range Borel lift and all finite meet-column equalities. -/
theorem scoped_bank_lift {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U) :
    ∃ e : Xh ↪ X,
      (∃ L : Padded → Padded, Measurable L ∧
        ∀ q : Padded, denote (L q) = (e ⟨denote q,denote_countable q⟩).val) ∧
      ∀ (α : Type*) (S : α → Xh),
        insert ∅ (range (meetColumn (fun a => (e (S a)).val))) =
          insert ∅ (range (meetColumn (fun a => (S a).val))) := by
  refine ⟨embedding B, ⟨lifted B,measurable_lifted B,denote_lifted B⟩,?_⟩
  intro α S
  exact stock_shape B (fun a => (S a).val)

end IU311FiniteSymbols

#print axioms IU311FiniteSymbols.stock_good
#print axioms IU311FiniteSymbols.scoped_bank_lift
