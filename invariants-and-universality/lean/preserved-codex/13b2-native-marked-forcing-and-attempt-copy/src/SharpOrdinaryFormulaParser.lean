import SharpFormulaProgram
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_formula_same_tag (i : Nat) (f : Formula) {a b c : Nat}
    (hb : (a,i,b) ∈ sharpFormulaReads i f)
    (hc : (a,i,c) ∈ sharpFormulaReads i f) : b = c := by
  cases f <;> simp [sharpFormulaReads] at hb hc <;>
    omega

theorem sharp_formula_reads_base (i : Nat) (f : Formula) {t j v : Nat}
    (h : (t,j,v) ∈ sharpFormulaReads i f) : j = i := by
  cases f <;> simp [sharpFormulaReads] at h <;> omega

theorem sharp_formula_tag_mask (V : ZFCModel.{0}) (i : Nat) (f : Formula) :
    ∃ m, V.mem m (sharpLiteralMasks V) ∧ ∀ t,
      V.mem t m ↔ ∃ g j, t = sharpTag V g ∧ (g,i,j) ∈ sharpFormulaReads i f := by
  cases f with
  | eq a b => exact ⟨_,sharp_eq_mask V,fun t => by
      simp only [V.laws.pair_spec,sharpFormulaReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      exact ⟨fun h => h.elim (fun e => ⟨0,a,e,.inl ⟨rfl,True.intro,rfl⟩⟩)
        (fun e => ⟨1,b,e,.inr ⟨rfl,True.intro,rfl⟩⟩),
        fun ⟨g,j,eq,h⟩ => h.elim (fun e => .inl (e.1 ▸ eq)) (fun e => .inr (e.1 ▸ eq))⟩⟩
  | mem a b => exact ⟨_,sharp_mem_mask V,fun t => by
      simp only [V.laws.pair_spec,sharpFormulaReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      exact ⟨fun h => h.elim (fun e => ⟨2,a,e,.inl ⟨rfl,True.intro,rfl⟩⟩)
        (fun e => ⟨3,b,e,.inr ⟨rfl,True.intro,rfl⟩⟩),
        fun ⟨g,j,eq,h⟩ => h.elim (fun e => .inl (e.1 ▸ eq)) (fun e => .inr (e.1 ▸ eq))⟩⟩
  | bot =>
    exact ⟨V.empty,sharp_empty_mask V,fun t => ⟨fun h => (V.laws.empty_spec _ h).elim,
      fun ⟨_,_,_,h⟩ => (List.not_mem_nil h).elim⟩⟩
  | imp a b =>
    have mask : V.mem (V.pair (sharpTag V 5) (sharpTag V 6)) (sharpLiteralMasks V) := by
      unfold sharpLiteralMasks
      exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
        ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
        (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
    exact ⟨_,mask,fun t => by
      simp only [V.laws.pair_spec,sharpFormulaReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      exact ⟨fun h => h.elim (fun e => ⟨5,i+1,e,.inl ⟨rfl,True.intro,rfl⟩⟩)
        (fun e => ⟨6,i+1+sharpFormulaSize a,e,.inr ⟨rfl,True.intro,rfl⟩⟩),
        fun ⟨g,j,eq,h⟩ => h.elim (fun e => .inl (e.1 ▸ eq)) (fun e => .inr (e.1 ▸ eq))⟩⟩
  | all a =>
    have mask : V.mem (V.singleton (sharpTag V 7)) (sharpLiteralMasks V) := by
      unfold sharpLiteralMasks
      exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
        ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
        (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
    exact ⟨_,mask,fun t => by
      change V.mem t (V.pair (sharpTag V 7) (sharpTag V 7)) ↔ _
      simp only [V.laws.pair_spec,sharpFormulaReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      exact ⟨fun h => ⟨7,i+1,h.elim id id,rfl,True.intro,rfl⟩,
        fun ⟨_,_,e,h⟩ => .inl (h.1 ▸ e)⟩⟩

/-- Compile ordinary finite membership syntax into the exact literal
parser internal to the actual model, with valid whole-stock ranks. -/
theorem sharp_compile_ordinary_formula {P : V.obj} (p : V.Product V.omega V.omega P)
    (start : Nat) (f : Formula) :
    ∃ e k, V.Map e V.omega (V.power P) ∧ V.Map k V.omega V.omega ∧
      sharpCodeGrammar V V.omega (sharpLiteralMasks V) e ∧
      sharpParserRanks V (sharpChildrenTags V) e k ∧
      ∀ i h, (i,h) ∈ sharpFormulaNodes start f → ∀ t j,
        (sharpTagAt V e t (sharpTag V i) j ↔ ∃ a b,
          (a,i,b) ∈ sharpFormulaReads i h ∧ t = sharpTag V a ∧ j = sharpTag V b) := by
  let N := sharpFormulaNodes start f
  let T := N.flatMap fun (i,h) => sharpFormulaReads i h
  let R := N.map fun (i,h) => (i,sharpFormulaSize h)
  obtain ⟨e,em,er⟩ := sharp_finite_literal_table V p T
  obtain ⟨k,km,kr⟩ := sharp_finite_literal_rank V R (fun a b c hb hc => by
    obtain ⟨⟨a',g⟩,gN,ag⟩ := List.mem_map.mp hb
    obtain ⟨⟨a'',h⟩,hN,ah⟩ := List.mem_map.mp hc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ag
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ah
    exact congrArg sharpFormulaSize (sharp_formula_node_unique start f gN hN))
  have raw (a i j : Nat) (rd : (a,i,j) ∈ T) :
      ∃ h, (i,h) ∈ N ∧ (a,i,j) ∈ sharpFormulaReads i h := by
    obtain ⟨⟨v,h⟩,vh,r⟩ := List.mem_flatMap.mp rd
    have eq := sharp_formula_reads_base _ _ r
    subst v
    exact ⟨h,vh,r⟩
  have read (i : Nat) (h : Formula) (ih : (i,h) ∈ N) (t j : V.obj) :
      sharpTagAt V e t (sharpTag V i) j ↔ ∃ a b,
        (a,i,b) ∈ sharpFormulaReads i h ∧ t = sharpTag V a ∧ j = sharpTag V b := by
    constructor
    · intro rd
      obtain ⟨a,v,b,r,rfl,vi,rfl⟩ := (er _ _ _).mp rd
      have eq := sharp_tag_injective V vi
      subst v
      obtain ⟨q,qN,tag⟩ := raw _ _ _ r
      have same := sharp_formula_node_unique start f qN ih
      exact ⟨a,b,same ▸ tag,rfl,rfl⟩
    · rintro ⟨a,b,r,rfl,rfl⟩
      exact (er _ _ _).mpr ⟨a,i,b,List.mem_flatMap.mpr ⟨(i,h),ih,r⟩,rfl,rfl,rfl⟩
  refine ⟨e,k,em,km,?_,?_,read⟩
  · constructor
    · intro t u x y _ ex ey
      obtain ⟨a,i,b,rd,rfl,rfl,rfl⟩ := (er _ _ _).mp ex
      obtain ⟨h,ih,tag⟩ := raw _ _ _ rd
      obtain ⟨a',c,ty,aa,rfl⟩ := (read _ _ ih _ _).mp ey
      have e := sharp_tag_injective V aa
      subst a'
      exact congrArg (sharpTag V) (sharp_formula_same_tag i h tag ty)
    · intro u uω
      by_cases yes : ∃ i h, u = sharpTag V i ∧ (i,h) ∈ N
      · obtain ⟨i,h,rfl,ih⟩ := yes
        obtain ⟨m,hm,mask⟩ := sharp_formula_tag_mask V i h
        refine ⟨m,hm,fun t _ => ?_⟩
        rw [mask]
        constructor
        · rintro ⟨j,r⟩
          obtain ⟨a,b,rd,tag,_⟩ := (read _ _ ih _ _).mp r
          exact ⟨a,b,tag,rd⟩
        · rintro ⟨a,b,rfl,rd⟩
          exact ⟨_,(read _ _ ih _ _).mpr ⟨a,b,rd,rfl,rfl⟩⟩
      · refine ⟨V.empty,sharp_empty_mask V,fun t _ => ?_⟩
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
          (fun e => .inl (sharp_tag_injective V e)) (fun e => .inr (.inl (sharp_tag_injective V e)))
      · exact .inr (.inr (sharp_tag_injective V (((V.laws.pair_spec _ _ _).mp q).elim id id)))
    have branch : ∃ x, (b,x) ∈ N ∧ sharpFormulaSize x < sharpFormulaSize h := by
      have ch := sharp_formula_node_children start f i h ih
      cases h with
      | eq p q => simp [sharpFormulaReads] at rd; omega
      | mem p q => simp [sharpFormulaReads] at rd; omega
      | bot => simp [sharpFormulaReads] at rd
      | imp p q =>
        simp [sharpFormulaReads] at rd
        rcases rd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨p,(ch.1 p q rfl).1,by simp [sharpFormulaSize]; omega⟩
        · exact ⟨q,(ch.1 p q rfl).2,by simp [sharpFormulaSize]⟩
      | all p =>
        simp [sharpFormulaReads] at rd
        obtain ⟨rfl,rfl⟩ := rd
        exact ⟨p,ch.2 p rfl,by simp [sharpFormulaSize]⟩
    obtain ⟨x,xh,lt⟩ := branch
    have erho := (map_at km hu).symm.trans (map_at km (kr _ _ (List.mem_map.mpr ⟨(i,h),ih,rfl⟩)))
    have esig := (map_at km hj).symm.trans (map_at km (kr _ _ (List.mem_map.mpr ⟨(b,x),xh,rfl⟩)))
    rw [erho,esig]
    exact sharp_tag_lt V _ _ lt

end IU13B2.Dyadic.InternalTree.Loom
