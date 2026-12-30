import SharpActualEMOrdinarySound
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}
-- The ordinary finite formula compiler isolated from the V33 sources.
-- The new prefix prevents a collision with the original chapter imports.

-- From SharpOldPaddedTables
private theorem emCompiler_unwrap_def (V : ZFCModel.{0}) (b t i j : Nat) :
    V.D (fun s => V.mem (V.ordered (s t) (V.ordered (s i) (s j))) (s b)) := by
  have h : V.D (fun s => ∃ z p, z = V.ordered (s i) (s j) ∧
      p = V.ordered (s t) z ∧ V.mem p (s b)) := by
    apply D.some
    apply D.some
    apply D.both
    · apply D.orderedEq
    apply D.both
    · apply D.orderedEq
    apply D.atom
  exact D.congr h fun s => ⟨fun ⟨_,_,rfl,rfl,v⟩ => v,fun v => ⟨_,_,rfl,rfl,v⟩⟩

-- From SharpFormulaProgram
def emCompiler_sharpFormulaSize : Formula → Nat
  | .eq .. | .mem .. | .bot => 1
  | .imp p q => 1 + emCompiler_sharpFormulaSize p + emCompiler_sharpFormulaSize q
  | .all p => 1 + emCompiler_sharpFormulaSize p

-- From SharpFormulaProgram
theorem emCompiler_sharp_formula_size_pos (f : Formula) : 0 < emCompiler_sharpFormulaSize f := by
  cases f <;> simp [emCompiler_sharpFormulaSize] <;> omega

-- From SharpFormulaProgram
def emCompiler_sharpFormulaNodes (i : Nat) : Formula → List (Nat × Formula)
  | .eq a b => [(i,.eq a b)]
  | .mem a b => [(i,.mem a b)]
  | .bot => [(i,.bot)]
  | .imp p q => (i,.imp p q) :: (emCompiler_sharpFormulaNodes (i+1) p ++
      emCompiler_sharpFormulaNodes (i+1+emCompiler_sharpFormulaSize p) q)
  | .all p => (i,.all p) :: emCompiler_sharpFormulaNodes (i+1) p

-- From SharpFormulaProgram
def emCompiler_sharpFormulaReads (i : Nat) : Formula → List (Nat × Nat × Nat)
  | .eq a b => [(0,i,a),(1,i,b)]
  | .mem a b => [(2,i,a),(3,i,b)]
  | .bot => []
  | .imp p _ => [(5,i,i+1),(6,i,i+1+emCompiler_sharpFormulaSize p)]
  | .all _ => [(7,i,i+1)]

-- From SharpLiteralTagBounds
theorem emCompiler_sharp_empty_mask (V : ZFCModel.{0}) :
    V.mem V.empty (sharpLiteralMasks V) := by
  unfold sharpLiteralMasks
  apply (V.laws.union_spec _ _).mpr
  refine ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩, (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

-- From SharpFiniteLiteralTable
def emCompiler_sharpListSet (V : ZFCModel.{0}) : List V.obj → V.obj
  | [] => V.empty
  | x :: xs => V.sUnion (V.pair (V.singleton x) (emCompiler_sharpListSet V xs))

-- From SharpFiniteLiteralTable
def emCompiler_sharpRankLiteral (V : ZFCModel.{0}) (R : List (Nat × Nat)) : V.obj :=
  emCompiler_sharpListSet V (R.map fun (i,j) => V.ordered (sharpTag V i) (sharpTag V j))

-- From SharpFiniteLiteralTable
theorem emCompiler_sharp_list_set_iff (V : ZFCModel.{0}) (xs : List V.obj) (x : V.obj) :
    V.mem x (emCompiler_sharpListSet V xs) ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => (V.laws.empty_spec x h).elim,fun h => (List.not_mem_nil h).elim⟩
  | cons a as ih =>
    change V.mem x (V.sUnion (V.pair (V.singleton a) (emCompiler_sharpListSet V as))) ↔ _
    rw [V.laws.union_spec,List.mem_cons]
    constructor
    · rintro ⟨z,m,h⟩
      rcases (V.laws.pair_spec _ _ _).mp m with rfl|rfl
      · exact .inl (((V.laws.pair_spec _ _ _).mp h).elim id id)
      · exact .inr (ih.mp h)
    · rintro (rfl|h)
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
      · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),ih.mpr h⟩

-- From SharpLiteralTagBounds
theorem emCompiler_sharp_tag_lt (V : ZFCModel.{0}) (a b : Nat) (h : a < b) :
    V.mem (sharpTag V a) (sharpTag V b) := by
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ b ih =>
    change V.mem (sharpTag V a) (V.succ (sharpTag V b))
    obtain e|e := Nat.lt_succ_iff_lt_or_eq.mp h
    · exact (V.mem_succ _ _).mpr (.inl (ih e))
    · exact (V.mem_succ _ _).mpr (.inr (congrArg (sharpTag V) e))

-- From SharpAtomicRootPrograms
theorem emCompiler_sharp_distinct_tags (V : ZFCModel.{0}) {a b : Nat} (hne : a ≠ b) :
    sharpTag V a ≠ sharpTag V b := by
  intro e
  rcases Nat.lt_or_gt_of_ne hne with p|p
  · have h := emCompiler_sharp_tag_lt V a b p
    rw [e] at h
    exact IU16410.not_self V _ h
  · have h := emCompiler_sharp_tag_lt V b a p
    rw [e] at h
    exact IU16410.not_self V _ h

-- From SharpFiniteLiteralTable
theorem emCompiler_sharp_tag_injective (V : ZFCModel.{0}) : Function.Injective (sharpTag V) :=
  fun _ _ e => Classical.byContradiction (fun h => emCompiler_sharp_distinct_tags V h e)

-- From SharpDecodedRootScope
theorem emCompiler_sharp_tag_natural (V : ZFCModel.{0}) (i : Nat) : V.mem (sharpTag V i) V.omega := by
  induction i with
  | zero => exact V.laws.infinity.1.1
  | succ i h => exact V.laws.infinity.1.2 _ h

-- From SharpFiniteLiteralTable
theorem emCompiler_sharp_finite_literal_rank (V : ZFCModel.{0}) (R : List (Nat × Nat))
    (functional : ∀ i j k, (i,j) ∈ R → (i,k) ∈ R → j = k) :
    ∃ f, V.Map f V.omega V.omega ∧
      (∀ i j, (i,j) ∈ R → V.atPair f (sharpTag V i) (sharpTag V j)) := by
  let B := emCompiler_sharpRankLiteral V R
  have er (x y : V.obj) : V.atPair B x y ↔
      ∃ i j, (i,j) ∈ R ∧ x = sharpTag V i ∧ y = sharpTag V j := by
    change V.mem (V.ordered x y) B ↔ _
    unfold B emCompiler_sharpRankLiteral
    rw [emCompiler_sharp_list_set_iff]
    constructor
    · rintro h
      obtain ⟨⟨i,j⟩,ij,e⟩ := List.mem_map.mp h
      obtain ⟨x',y'⟩ := ordered_inj (M := V) e
      exact ⟨i,j,ij,x'.symm,y'.symm⟩
    · rintro ⟨i,j,h,rfl,rfl⟩
      exact List.mem_map.mpr ⟨(i,j),h,rfl⟩
  obtain ⟨f,fr⟩ := V.relate V.omega V.omega (push B (V.env V.empty))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∨
      (¬ ∃ y, V.atPair (s 2) (s 0) y) ∧ s 1 = s 3) (by int16410)
  change V.Rel V.omega V.omega f (fun x y => V.atPair B x y ∨
    (¬ ∃ y, V.atPair B x y) ∧ y = V.empty) at fr
  obtain ⟨fm,_⟩ := fr.map (fun x _ => by
    by_cases hy : ∃ y, V.atPair B x y
    · obtain ⟨y,hy⟩ := hy
      obtain ⟨i,j,ij,rfl,rfl⟩ := (er _ _).mp hy
      refine ⟨_,emCompiler_sharp_tag_natural V j,.inl hy,?_⟩
      rintro y _ (hy'|⟨no,_⟩)
      · obtain ⟨i',j',ij',eq,rfl⟩ := (er _ _).mp hy'
        have iq := emCompiler_sharp_tag_injective V eq
        subst i'
        exact congrArg (sharpTag V) (functional _ _ _ ij' ij)
      · exact (no ⟨_,hy⟩).elim
    · exact ⟨_,V.laws.infinity.1.1,.inr ⟨hy,rfl⟩,fun y _ h =>
        h.elim (fun e => (hy ⟨y,e⟩).elim) And.right⟩)
  exact ⟨f,fm,fun i j h => (fr.2 _ _ (emCompiler_sharp_tag_natural V i) (emCompiler_sharp_tag_natural V j)).mpr
    (.inl ((er _ _).mpr ⟨i,j,h,rfl,rfl⟩))⟩

-- From SharpFiniteLiteralTable
def emCompiler_sharpEdgeLiteral (V : ZFCModel.{0}) (T : List (Nat × Nat × Nat)) : V.obj :=
  emCompiler_sharpListSet V (T.map fun (t,i,j) => V.ordered (sharpTag V t) (V.ordered (sharpTag V i) (sharpTag V j)))

-- From SharpOldPaddedTables
def emCompiler_sharpRecoveredTag (V : ZFCModel.{0}) (C B tag i j : V.obj) : Prop :=
  V.mem i C ∧ V.mem (V.ordered tag (V.ordered i j)) B

-- From SharpOldPaddedTables
theorem emCompiler_sharp_old_padded_tables (B C P : V.obj) (p : V.Product V.omega V.omega P) :
    ∃ e, V.Map e V.omega (V.power P) ∧
      ∀ tag i j, V.mem tag V.omega → V.mem i V.omega → V.mem j V.omega →
        (sharpTagAt V e tag i j ↔ emCompiler_sharpRecoveredTag V C B tag i j) := by
  let Row (tag A : V.obj) := ∀ i j, V.mem i V.omega → V.mem j V.omega →
    (V.atPair A i j ↔ emCompiler_sharpRecoveredTag V C B tag i j)
  obtain ⟨e,rel⟩ := V.relate V.omega (V.power P) (push V.omega (push C (V.env B)))
    (fun s => ∀ i j, V.mem i (s 2) → V.mem j (s 2) →
      (V.atPair (s 1) i j ↔ emCompiler_sharpRecoveredTag V (s 3) (s 4) (s 0) i j))
    (by
      unfold emCompiler_sharpRecoveredTag
      repeat first
        | apply emCompiler_unwrap_def
        | apply D.atom
        | apply D.atPair
        | apply D.every
        | apply D.imp
        | apply D.iff
        | apply D.both)
  change V.Rel V.omega (V.power P) e Row at rel
  obtain ⟨em,rd⟩ := rel.map (fun tag htag => by
    obtain ⟨A,hA⟩ := V.cut P (push C (push B (V.env tag)))
      (fun s => ∃ i j, s 0 = V.ordered i j ∧ emCompiler_sharpRecoveredTag V (s 1) (s 2) (s 3) i j)
      (by
        unfold emCompiler_sharpRecoveredTag
        repeat first
          | apply emCompiler_unwrap_def
          | apply D.some
          | apply D.orderedEq
          | apply D.atom
          | apply D.both)
    have sub : V.sub A P := fun x hx => ((hA x).mp hx).1
    have read : Row tag A := by
      intro i j hi hj
      change V.mem (V.ordered i j) A ↔ emCompiler_sharpRecoveredTag V C B tag i j
      rw [hA]
      constructor
      · rintro ⟨_,i',j',eq,val⟩
        obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
        exact val
      · exact fun val => ⟨(p _).mpr ⟨i,j,hi,hj,rfl⟩,i,j,rfl,val⟩
    refine ⟨A,(V.laws.power_spec _ _).mpr sub,read,?_⟩
    intro A' a' read'
    apply V.laws.ext
    intro x
    constructor
    · intro hx
      obtain ⟨i,j,hi,hj,rfl⟩ := (p x).mp ((V.laws.power_spec _ _).mp a' _ hx)
      exact (read _ _ hi hj).mpr ((read' _ _ hi hj).mp hx)
    · intro hx
      obtain ⟨i,j,hi,hj,rfl⟩ := (p x).mp (sub _ hx)
      exact (read' _ _ hi hj).mpr ((read _ _ hi hj).mp hx))
  refine ⟨e,em,?_⟩
  intro tag i j ht hi hj
  constructor
  · rintro ⟨A,hA,r⟩
    rw [← map_at em hA] at r
    exact (rd tag ht i j hi hj).mp r
  · intro val
    exact ⟨_,(em.2 _ ht).2,(rd tag ht i j hi hj).mpr val⟩

-- From SharpRootedLiteralReads
theorem emCompiler_sharp_tag_index_range {P e : V.obj} (p : V.Product V.omega V.omega P)
    (data : V.Map e V.omega (V.power P)) {tag i j : V.obj}
    (h : sharpTagAt V e tag i j) : V.mem tag V.omega ∧ V.mem i V.omega ∧ V.mem j V.omega := by
  obtain ⟨A,a,q⟩ := h
  obtain ⟨ht,hA⟩ := pair_domain data a
  obtain ⟨i',j',hi,hj,he⟩ := (p _).mp ((V.laws.power_spec _ _).mp hA _ q)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) he
  exact ⟨ht,hi,hj⟩

-- From SharpFiniteLiteralTable
theorem emCompiler_sharp_finite_literal_table (V : ZFCModel.{0})
    {P : V.obj} (p : V.Product V.omega V.omega P) (T : List (Nat × Nat × Nat)) :
    ∃ e, V.Map e V.omega (V.power P) ∧
      ∀ t i j, (sharpTagAt V e t i j ↔
        ∃ a b c, (a,b,c) ∈ T ∧ t = sharpTag V a ∧ i = sharpTag V b ∧ j = sharpTag V c) := by
  obtain ⟨e,em,read⟩ := emCompiler_sharp_old_padded_tables (emCompiler_sharpEdgeLiteral V T) V.omega P p
  refine ⟨e,em,?_⟩
  intro t i j
  constructor
  · intro h
    obtain ⟨ht,hi,hj⟩ := emCompiler_sharp_tag_index_range p em h
    have belong := ((read _ _ _ ht hi hj).mp h).2
    unfold emCompiler_sharpEdgeLiteral at belong
    obtain ⟨⟨a,b,c⟩,abc,eq⟩ := List.mem_map.mp ((emCompiler_sharp_list_set_iff _ _ _).mp belong)
    obtain ⟨e1,er⟩ := ordered_inj (M := V) eq
    obtain ⟨e2,e3⟩ := ordered_inj (M := V) er
    exact ⟨a,b,c,abc,e1.symm,e2.symm,e3.symm⟩
  · rintro ⟨a,b,c,h,rfl,rfl,rfl⟩
    have ha := emCompiler_sharp_tag_natural V a
    have hb := emCompiler_sharp_tag_natural V b
    have hc := emCompiler_sharp_tag_natural V c
    exact (read _ _ _ ha hb hc).mpr ⟨hb,(emCompiler_sharp_list_set_iff _ _ _).mpr
      (List.mem_map.mpr ⟨(a,b,c),h,rfl⟩)⟩

-- From SharpFormulaProgram
theorem emCompiler_sharp_formula_node_root (i : Nat) (f : Formula) : (i,f) ∈ emCompiler_sharpFormulaNodes i f := by
  cases f <;> simp [emCompiler_sharpFormulaNodes]

-- From SharpFormulaProgram
theorem emCompiler_sharp_formula_node_children (i : Nat) (f : Formula) (j : Nat) (g : Formula)
    (h : (j,g) ∈ emCompiler_sharpFormulaNodes i f) :
    (∀ p q, g = .imp p q → (j+1,p) ∈ emCompiler_sharpFormulaNodes i f ∧
      (j+1+emCompiler_sharpFormulaSize p,q) ∈ emCompiler_sharpFormulaNodes i f) ∧
    (∀ p, g = .all p → (j+1,p) ∈ emCompiler_sharpFormulaNodes i f) := by
  induction f generalizing i j g with
  | eq a b =>
    simp [emCompiler_sharpFormulaNodes] at h
    obtain ⟨_,rfl⟩ := h
    constructor
    · intro p q e; cases e
    · intro p e; cases e
  | mem a b =>
    simp [emCompiler_sharpFormulaNodes] at h
    obtain ⟨_,rfl⟩ := h
    constructor
    · intro p q e; cases e
    · intro p e; cases e
  | bot =>
    simp [emCompiler_sharpFormulaNodes] at h
    obtain ⟨_,rfl⟩ := h
    constructor
    · intro p q e; cases e
    · intro p e; cases e
  | imp l r hl hr =>
    simp only [emCompiler_sharpFormulaNodes,List.mem_cons,List.mem_append,Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl,rfl⟩|h|h
    · constructor
      · intro p q e
        cases e
        exact ⟨.inr (.inl (emCompiler_sharp_formula_node_root _ _)), .inr (.inr (emCompiler_sharp_formula_node_root _ _))⟩
      · intro p e
        cases e
    · obtain ⟨L,R⟩ := hl _ _ _ h
      exact ⟨fun p q eq => ⟨.inr (.inl (L _ _ eq).1),.inr (.inl (L _ _ eq).2)⟩,
        fun p eq => .inr (.inl (R _ eq))⟩
    · obtain ⟨L,R⟩ := hr _ _ _ h
      exact ⟨fun p q eq => ⟨.inr (.inr (L _ _ eq).1),.inr (.inr (L _ _ eq).2)⟩,
        fun p eq => .inr (.inr (R _ eq))⟩
  | all l hl =>
    simp only [emCompiler_sharpFormulaNodes,List.mem_cons,Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl,rfl⟩|h
    · constructor
      · intro p q e
        cases e
      · intro p e
        cases e
        exact .inr (emCompiler_sharp_formula_node_root _ _)
    · obtain ⟨L,R⟩ := hl _ _ _ h
      exact ⟨fun p q eq => ⟨.inr (L _ _ eq).1,.inr (L _ _ eq).2⟩,
        fun p eq => .inr (R _ eq)⟩

-- From SharpFormulaProgram
theorem emCompiler_sharp_formula_node_range {j : Nat} {g : Formula} (i : Nat) (f : Formula)
    (h : (j,g) ∈ emCompiler_sharpFormulaNodes i f) : i ≤ j ∧ j < i + emCompiler_sharpFormulaSize f := by
  induction f generalizing i with
  | eq a b => simp [emCompiler_sharpFormulaNodes,emCompiler_sharpFormulaSize] at h ⊢; omega
  | mem a b => simp [emCompiler_sharpFormulaNodes,emCompiler_sharpFormulaSize] at h ⊢; omega
  | bot => simp [emCompiler_sharpFormulaNodes,emCompiler_sharpFormulaSize] at h ⊢; omega
  | imp p q hp hq =>
    simp only [emCompiler_sharpFormulaNodes,List.mem_cons,List.mem_append,Prod.mk.injEq] at h
    simp only [emCompiler_sharpFormulaSize]
    rcases h with ⟨rfl,_⟩|h|h
    · omega
    · obtain ⟨_,lt⟩ := hp (i+1) h; omega
    · obtain ⟨_,lt⟩ := hq (i+1+emCompiler_sharpFormulaSize p) h; omega
  | all p hp =>
    simp only [emCompiler_sharpFormulaNodes,List.mem_cons,Prod.mk.injEq] at h
    simp only [emCompiler_sharpFormulaSize]
    rcases h with ⟨rfl,_⟩|h
    · omega
    · obtain ⟨_,lt⟩ := hp (i+1) h; omega

-- From SharpFormulaProgram
theorem emCompiler_sharp_formula_node_unique (i : Nat) (f : Formula) {j : Nat} {g h : Formula}
    (gN : (j,g) ∈ emCompiler_sharpFormulaNodes i f) (hN : (j,h) ∈ emCompiler_sharpFormulaNodes i f) : g = h := by
  induction f generalizing i j g h with
  | eq a b => simp [emCompiler_sharpFormulaNodes] at gN hN; exact gN.2.trans hN.2.symm
  | mem a b => simp [emCompiler_sharpFormulaNodes] at gN hN; exact gN.2.trans hN.2.symm
  | bot => simp [emCompiler_sharpFormulaNodes] at gN hN; exact gN.2.trans hN.2.symm
  | imp p q hp hq =>
    simp only [emCompiler_sharpFormulaNodes,List.mem_cons,List.mem_append,Prod.mk.injEq] at gN hN
    rcases gN with ⟨ge,gf⟩|g|g <;> rcases hN with ⟨he,hf⟩|h|h
    · exact gf.trans hf.symm
    · obtain ⟨l,_⟩ := emCompiler_sharp_formula_node_range _ _ h; omega
    · obtain ⟨l,_⟩ := emCompiler_sharp_formula_node_range _ _ h; omega
    · obtain ⟨l,_⟩ := emCompiler_sharp_formula_node_range _ _ g; omega
    · exact hp _ g h
    · obtain ⟨_,ll⟩ := emCompiler_sharp_formula_node_range _ _ g
      obtain ⟨lr,_⟩ := emCompiler_sharp_formula_node_range _ _ h; omega
    · obtain ⟨l,_⟩ := emCompiler_sharp_formula_node_range _ _ g; omega
    · obtain ⟨ll,_⟩ := emCompiler_sharp_formula_node_range _ _ g
      obtain ⟨_,lr⟩ := emCompiler_sharp_formula_node_range _ _ h; omega
    · exact hq _ g h
  | all p hp =>
    simp only [emCompiler_sharpFormulaNodes,List.mem_cons,Prod.mk.injEq] at gN hN
    rcases gN with ⟨ge,gf⟩|g <;> rcases hN with ⟨he,hf⟩|h
    · exact gf.trans hf.symm
    · obtain ⟨l,_⟩ := emCompiler_sharp_formula_node_range _ _ h; omega
    · obtain ⟨l,_⟩ := emCompiler_sharp_formula_node_range _ _ g; omega
    · exact hp _ g h

-- From SharpOrdinaryFormulaParser
theorem emCompiler_sharp_formula_reads_base (i : Nat) (f : Formula) {t j v : Nat}
    (h : (t,j,v) ∈ emCompiler_sharpFormulaReads i f) : j = i := by
  cases f <;> simp [emCompiler_sharpFormulaReads] at h <;> omega

-- From SharpOrdinaryFormulaParser
theorem emCompiler_sharp_formula_same_tag (i : Nat) (f : Formula) {a b c : Nat}
    (hb : (a,i,b) ∈ emCompiler_sharpFormulaReads i f)
    (hc : (a,i,c) ∈ emCompiler_sharpFormulaReads i f) : b = c := by
  cases f <;> simp [emCompiler_sharpFormulaReads] at hb hc <;>
    omega

-- From SharpAtomicRootPrograms
theorem emCompiler_sharp_eq_mask (V : ZFCModel.{0}) :
    V.mem (V.pair (sharpTag V 0) (sharpTag V 1)) (sharpLiteralMasks V) := by
  unfold sharpLiteralMasks
  apply (V.laws.union_spec _ _).mpr
  exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

-- From SharpAtomicRootPrograms
theorem emCompiler_sharp_mem_mask (V : ZFCModel.{0}) :
    V.mem (V.pair (sharpTag V 2) (sharpTag V 3)) (sharpLiteralMasks V) := by
  unfold sharpLiteralMasks
  apply (V.laws.union_spec _ _).mpr
  exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

-- From SharpOrdinaryFormulaParser
theorem emCompiler_sharp_formula_tag_mask (V : ZFCModel.{0}) (i : Nat) (f : Formula) :
    ∃ m, V.mem m (sharpLiteralMasks V) ∧ ∀ t,
      V.mem t m ↔ ∃ g j, t = sharpTag V g ∧ (g,i,j) ∈ emCompiler_sharpFormulaReads i f := by
  cases f with
  | eq a b => exact ⟨_,emCompiler_sharp_eq_mask V,fun t => by
      simp only [V.laws.pair_spec,emCompiler_sharpFormulaReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      exact ⟨fun h => h.elim (fun e => ⟨0,a,e,.inl ⟨rfl,True.intro,rfl⟩⟩)
        (fun e => ⟨1,b,e,.inr ⟨rfl,True.intro,rfl⟩⟩),
        fun ⟨g,j,eq,h⟩ => h.elim (fun e => .inl (e.1 ▸ eq)) (fun e => .inr (e.1 ▸ eq))⟩⟩
  | mem a b => exact ⟨_,emCompiler_sharp_mem_mask V,fun t => by
      simp only [V.laws.pair_spec,emCompiler_sharpFormulaReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      exact ⟨fun h => h.elim (fun e => ⟨2,a,e,.inl ⟨rfl,True.intro,rfl⟩⟩)
        (fun e => ⟨3,b,e,.inr ⟨rfl,True.intro,rfl⟩⟩),
        fun ⟨g,j,eq,h⟩ => h.elim (fun e => .inl (e.1 ▸ eq)) (fun e => .inr (e.1 ▸ eq))⟩⟩
  | bot =>
    exact ⟨V.empty,emCompiler_sharp_empty_mask V,fun t => ⟨fun h => (V.laws.empty_spec _ h).elim,
      fun ⟨_,_,_,h⟩ => (List.not_mem_nil h).elim⟩⟩
  | imp a b =>
    have mask : V.mem (V.pair (sharpTag V 5) (sharpTag V 6)) (sharpLiteralMasks V) := by
      unfold sharpLiteralMasks
      exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
        ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
        (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
    exact ⟨_,mask,fun t => by
      simp only [V.laws.pair_spec,emCompiler_sharpFormulaReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      exact ⟨fun h => h.elim (fun e => ⟨5,i+1,e,.inl ⟨rfl,True.intro,rfl⟩⟩)
        (fun e => ⟨6,i+1+emCompiler_sharpFormulaSize a,e,.inr ⟨rfl,True.intro,rfl⟩⟩),
        fun ⟨g,j,eq,h⟩ => h.elim (fun e => .inl (e.1 ▸ eq)) (fun e => .inr (e.1 ▸ eq))⟩⟩
  | all a =>
    have mask : V.mem (V.singleton (sharpTag V 7)) (sharpLiteralMasks V) := by
      unfold sharpLiteralMasks
      exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
        ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
        (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
    exact ⟨_,mask,fun t => by
      change V.mem t (V.pair (sharpTag V 7) (sharpTag V 7)) ↔ _
      simp only [V.laws.pair_spec,emCompiler_sharpFormulaReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      exact ⟨fun h => ⟨7,i+1,h.elim id id,rfl,True.intro,rfl⟩,
        fun ⟨_,_,e,h⟩ => .inl (h.1 ▸ e)⟩⟩

-- From SharpOrdinaryFormulaParser
theorem emCompiler_sharp_compile_ordinary_formula {P : V.obj} (p : V.Product V.omega V.omega P)
    (start : Nat) (f : Formula) :
    ∃ e k, V.Map e V.omega (V.power P) ∧ V.Map k V.omega V.omega ∧
      sharpCodeGrammar V V.omega (sharpLiteralMasks V) e ∧
      sharpParserRanks V (sharpChildrenTags V) e k ∧
      ∀ i h, (i,h) ∈ emCompiler_sharpFormulaNodes start f → ∀ t j,
        (sharpTagAt V e t (sharpTag V i) j ↔ ∃ a b,
          (a,i,b) ∈ emCompiler_sharpFormulaReads i h ∧ t = sharpTag V a ∧ j = sharpTag V b) := by
  let N := emCompiler_sharpFormulaNodes start f
  let T := N.flatMap fun (i,h) => emCompiler_sharpFormulaReads i h
  let R := N.map fun (i,h) => (i,emCompiler_sharpFormulaSize h)
  obtain ⟨e,em,er⟩ := emCompiler_sharp_finite_literal_table V p T
  obtain ⟨k,km,kr⟩ := emCompiler_sharp_finite_literal_rank V R (fun a b c hb hc => by
    obtain ⟨⟨a',g⟩,gN,ag⟩ := List.mem_map.mp hb
    obtain ⟨⟨a'',h⟩,hN,ah⟩ := List.mem_map.mp hc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ag
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ah
    exact congrArg emCompiler_sharpFormulaSize (emCompiler_sharp_formula_node_unique start f gN hN))
  have raw (a i j : Nat) (rd : (a,i,j) ∈ T) :
      ∃ h, (i,h) ∈ N ∧ (a,i,j) ∈ emCompiler_sharpFormulaReads i h := by
    obtain ⟨⟨v,h⟩,vh,r⟩ := List.mem_flatMap.mp rd
    have eq := emCompiler_sharp_formula_reads_base _ _ r
    subst v
    exact ⟨h,vh,r⟩
  have read (i : Nat) (h : Formula) (ih : (i,h) ∈ N) (t j : V.obj) :
      sharpTagAt V e t (sharpTag V i) j ↔ ∃ a b,
        (a,i,b) ∈ emCompiler_sharpFormulaReads i h ∧ t = sharpTag V a ∧ j = sharpTag V b := by
    constructor
    · intro rd
      obtain ⟨a,v,b,r,rfl,vi,rfl⟩ := (er _ _ _).mp rd
      have eq := emCompiler_sharp_tag_injective V vi
      subst v
      obtain ⟨q,qN,tag⟩ := raw _ _ _ r
      have same := emCompiler_sharp_formula_node_unique start f qN ih
      exact ⟨a,b,same ▸ tag,rfl,rfl⟩
    · rintro ⟨a,b,r,rfl,rfl⟩
      exact (er _ _ _).mpr ⟨a,i,b,List.mem_flatMap.mpr ⟨(i,h),ih,r⟩,rfl,rfl,rfl⟩
  refine ⟨e,k,em,km,?_,?_,read⟩
  · constructor
    · intro t u x y _ ex ey
      obtain ⟨a,i,b,rd,rfl,rfl,rfl⟩ := (er _ _ _).mp ex
      obtain ⟨h,ih,tag⟩ := raw _ _ _ rd
      obtain ⟨a',c,ty,aa,rfl⟩ := (read _ _ ih _ _).mp ey
      have e := emCompiler_sharp_tag_injective V aa
      subst a'
      exact congrArg (sharpTag V) (emCompiler_sharp_formula_same_tag i h tag ty)
    · intro u uω
      by_cases yes : ∃ i h, u = sharpTag V i ∧ (i,h) ∈ N
      · obtain ⟨i,h,rfl,ih⟩ := yes
        obtain ⟨m,hm,mask⟩ := emCompiler_sharp_formula_tag_mask V i h
        refine ⟨m,hm,fun t _ => ?_⟩
        rw [mask]
        constructor
        · rintro ⟨j,r⟩
          obtain ⟨a,b,rd,tag,_⟩ := (read _ _ ih _ _).mp r
          exact ⟨a,b,tag,rd⟩
        · rintro ⟨a,b,rfl,rd⟩
          exact ⟨_,(read _ _ ih _ _).mpr ⟨a,b,rd,rfl,rfl⟩⟩
      · refine ⟨V.empty,emCompiler_sharp_empty_mask V,fun t _ => ?_⟩
        constructor
        · rintro ⟨j,h⟩
          obtain ⟨a,i,b,rd,_,r,_⟩ := (er _ _ _).mp h
          obtain ⟨g,hg,_⟩ := raw _ _ _ rd
          exact (yes ⟨i,g,r,hg⟩).elim
        · exact fun h => (V.laws.empty_spec _ h).elim
  · intro t u j ρ σ ht edge hu hj
    obtain ⟨a,i,b,r,rfl,rfl,rfl⟩ := (er _ _ _).mp edge
    obtain ⟨h,ih,rd⟩ := raw _ _ _ r
    have ct : a = 5 ∨ a = 6 ∨ a = 7 := by
      unfold sharpChildrenTags at ht
      obtain ⟨X,hX,q⟩ := (V.laws.union_spec _ _).mp ht
      rcases (V.laws.pair_spec _ _ _).mp hX with rfl|rfl
      · exact ((V.laws.pair_spec _ _ _).mp q).elim
          (fun e => .inl (emCompiler_sharp_tag_injective V e)) (fun e => .inr (.inl (emCompiler_sharp_tag_injective V e)))
      · exact .inr (.inr (emCompiler_sharp_tag_injective V (((V.laws.pair_spec _ _ _).mp q).elim id id)))
    have branch : ∃ x, (b,x) ∈ N ∧ emCompiler_sharpFormulaSize x < emCompiler_sharpFormulaSize h := by
      have ch := emCompiler_sharp_formula_node_children start f i h ih
      cases h with
      | eq p q => simp [emCompiler_sharpFormulaReads] at rd; omega
      | mem p q => simp [emCompiler_sharpFormulaReads] at rd; omega
      | bot => simp [emCompiler_sharpFormulaReads] at rd
      | imp p q =>
        simp [emCompiler_sharpFormulaReads] at rd
        rcases rd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨p,(ch.1 p q rfl).1,by simp [emCompiler_sharpFormulaSize]; omega⟩
        · exact ⟨q,(ch.1 p q rfl).2,by simp [emCompiler_sharpFormulaSize]; omega⟩
      | all p =>
        simp [emCompiler_sharpFormulaReads] at rd
        obtain ⟨rfl,rfl⟩ := rd
        exact ⟨p,ch.2 p rfl,by simp [emCompiler_sharpFormulaSize]⟩
    obtain ⟨x,xh,lt⟩ := branch
    have erho := (map_at km hu).symm.trans (map_at km (kr _ _ (List.mem_map.mpr ⟨(i,h),ih,rfl⟩)))
    have esig := (map_at km hj).symm.trans (map_at km (kr _ _ (List.mem_map.mpr ⟨(b,x),xh,rfl⟩)))
    rw [erho,esig]
    exact emCompiler_sharp_tag_lt V _ _ lt

-- From SharpOrdinaryFrameReads
def emCompiler_sharpProgramCode (V : ZFCModel.{0}) (e k : V.obj) (i : Nat) : V.obj :=
  V.ordered (V.ordered e k) (sharpTag V i)

-- From SharpRootFrameMatching
theorem emCompiler_sharp_literal_root_read (V : ZFCModel.{0}) (e k i t x : V.obj) :
    sharpRootRead V t (V.ordered (V.ordered e k) i) x ↔ sharpTagAt V e t i x := by
  constructor
  · rintro ⟨e',k',i',p,rfl,eq,h⟩
    obtain ⟨eq',rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq'
    exact h
  · intro h
    exact ⟨_,_,_,_,rfl,rfl,h⟩

-- From SharpCrossPrefixBinary
theorem emCompiler_sharp_rel_bound_cross {V : ZFCModel.{0}} {X Y B : V.obj}
    {P : V.obj → V.obj → Prop} (r : V.Rel X Y B P) {p q : V.obj}
    (h : V.atPair B p q) : V.mem p X ∧ V.mem q Y := by
  obtain ⟨a,b,ha,hb,e⟩ := r.1 _ h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact ⟨ha,hb⟩

-- From SharpOrdinaryFrameReads
theorem emCompiler_sharp_program_atom_read (V : ZFCModel.{0}) {C e k R : V.obj}
    (i t : Nat) (f : Formula)
    (H : ∀ t j, (sharpTagAt V e t (sharpTag V i) j ↔ ∃ a b,
        (a,i,b) ∈ emCompiler_sharpFormulaReads i f ∧ t = sharpTag V a ∧ j = sharpTag V b))
    (hc : V.mem (emCompiler_sharpProgramCode V e k i) C)
    (hr : V.Rel C V.omega R (sharpRootRead V (sharpTag V t)))
    (j : V.obj) :
    V.atPair R (emCompiler_sharpProgramCode V e k i) j ↔
      ∃ n, (t,i,n) ∈ emCompiler_sharpFormulaReads i f ∧ j = sharpTag V n := by
  have cv (hj : V.mem j V.omega) := (hr.2 _ _ hc hj).trans
    ((emCompiler_sharp_literal_root_read V e k (sharpTag V i) (sharpTag V t) j).trans
      (H (sharpTag V t) j))
  constructor
  · intro h
    obtain ⟨a,b,hb,ta,jb⟩ := (cv (emCompiler_sharp_rel_bound_cross hr h).2).mp h
    have eq := emCompiler_sharp_tag_injective V ta
    subst a
    exact ⟨b,hb,jb⟩
  · rintro ⟨b,hb,rfl⟩
    exact (cv (emCompiler_sharp_tag_natural V b)).mpr ⟨t,b,hb,rfl,rfl⟩

-- From SharpRootFrameMatching
theorem emCompiler_sharp_literal_child_read (V : ZFCModel.{0}) (e k i t q : V.obj) :
    sharpChildRead V t (V.ordered (V.ordered e k) i) q ↔
      ∃ x, q = V.ordered (V.ordered e k) x ∧ sharpTagAt V e t i x := by
  constructor
  · rintro ⟨e',k',i',x,p,rfl,eq,h,rd⟩
    obtain ⟨eq',rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq'
    exact ⟨x,h,rd⟩
  · rintro ⟨x,eq,rd⟩
    exact ⟨_,_,_,x,_,rfl,rfl,eq,rd⟩

-- From SharpOrdinaryFrameReads
theorem emCompiler_sharp_program_child_read (V : ZFCModel.{0}) {C e k R : V.obj}
    (i t : Nat) (f : Formula)
    (H : ∀ t j, (sharpTagAt V e t (sharpTag V i) j ↔ ∃ a b,
        (a,i,b) ∈ emCompiler_sharpFormulaReads i f ∧ t = sharpTag V a ∧ j = sharpTag V b))
    (hc : V.mem (emCompiler_sharpProgramCode V e k i) C)
    (hr : V.Rel C C R (sharpChildRead V (sharpTag V t)))
    (j : V.obj) :
    V.atPair R (emCompiler_sharpProgramCode V e k i) j ↔
      ∃ n, (t,i,n) ∈ emCompiler_sharpFormulaReads i f ∧ j = emCompiler_sharpProgramCode V e k n ∧ V.mem j C := by
  constructor
  · intro h
    have hj := (emCompiler_sharp_rel_bound_cross hr h).2
    obtain ⟨u,eq,rd⟩ := (emCompiler_sharp_literal_child_read V e k (sharpTag V i) (sharpTag V t) j).mp
      ((hr.2 _ _ hc hj).mp h)
    obtain ⟨a,b,hb,ta,rfl⟩ := (H _ _).mp rd
    have ae := emCompiler_sharp_tag_injective V ta
    subst a
    exact ⟨b,hb,eq,hj⟩
  · rintro ⟨b,hb,rfl,hj⟩
    apply (hr.2 _ _ hc hj).mpr
    exact (emCompiler_sharp_literal_child_read V e k (sharpTag V i) (sharpTag V t) _).mpr
      ⟨_,rfl,(H _ _).mpr ⟨t,b,hb,rfl,rfl⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
