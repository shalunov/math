import SharpFiniteLiteralTable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

def sharpFormulaSize : Formula → Nat
  | .eq .. | .mem .. | .bot => 1
  | .imp p q => 1 + sharpFormulaSize p + sharpFormulaSize q
  | .all p => 1 + sharpFormulaSize p

def sharpFormulaNodes (i : Nat) : Formula → List (Nat × Formula)
  | .eq a b => [(i,.eq a b)]
  | .mem a b => [(i,.mem a b)]
  | .bot => [(i,.bot)]
  | .imp p q => (i,.imp p q) :: (sharpFormulaNodes (i+1) p ++
      sharpFormulaNodes (i+1+sharpFormulaSize p) q)
  | .all p => (i,.all p) :: sharpFormulaNodes (i+1) p

def sharpFormulaReads (i : Nat) : Formula → List (Nat × Nat × Nat)
  | .eq a b => [(0,i,a),(1,i,b)]
  | .mem a b => [(2,i,a),(3,i,b)]
  | .bot => []
  | .imp p _ => [(5,i,i+1),(6,i,i+1+sharpFormulaSize p)]
  | .all _ => [(7,i,i+1)]

theorem sharp_formula_size_pos (f : Formula) : 0 < sharpFormulaSize f := by
  cases f <;> simp [sharpFormulaSize]

theorem sharp_formula_node_root (i : Nat) (f : Formula) : (i,f) ∈ sharpFormulaNodes i f := by
  cases f <;> simp [sharpFormulaNodes]

theorem sharp_formula_node_range {j : Nat} {g : Formula} (i : Nat) (f : Formula)
    (h : (j,g) ∈ sharpFormulaNodes i f) : i ≤ j ∧ j < i + sharpFormulaSize f := by
  induction f generalizing i with
  | eq a b => simp [sharpFormulaNodes,sharpFormulaSize] at h ⊢; omega
  | mem a b => simp [sharpFormulaNodes,sharpFormulaSize] at h ⊢; omega
  | bot => simp [sharpFormulaNodes,sharpFormulaSize] at h ⊢; omega
  | imp p q hp hq =>
    simp only [sharpFormulaNodes,List.mem_cons,List.mem_append,Prod.mk.injEq] at h
    simp only [sharpFormulaSize]
    rcases h with ⟨rfl,_⟩|h|h
    · omega
    · obtain ⟨_,lt⟩ := hp (i+1) h; omega
    · obtain ⟨_,lt⟩ := hq (i+1+sharpFormulaSize p) h; omega
  | all p hp =>
    simp only [sharpFormulaNodes,List.mem_cons,Prod.mk.injEq] at h
    simp only [sharpFormulaSize]
    rcases h with ⟨rfl,_⟩|h
    · omega
    · obtain ⟨_,lt⟩ := hp (i+1) h; omega

theorem sharp_formula_node_unique (i : Nat) (f : Formula) {j : Nat} {g h : Formula}
    (gN : (j,g) ∈ sharpFormulaNodes i f) (hN : (j,h) ∈ sharpFormulaNodes i f) : g = h := by
  induction f generalizing i j g h with
  | eq a b => simp [sharpFormulaNodes] at gN hN; exact gN.2.trans hN.2.symm
  | mem a b => simp [sharpFormulaNodes] at gN hN; exact gN.2.trans hN.2.symm
  | bot => simp [sharpFormulaNodes] at gN hN; exact gN.2.trans hN.2.symm
  | imp p q hp hq =>
    simp only [sharpFormulaNodes,List.mem_cons,List.mem_append,Prod.mk.injEq] at gN hN
    rcases gN with ⟨ge,gf⟩|g|g <;> rcases hN with ⟨he,hf⟩|h|h
    · exact gf.trans hf.symm
    · obtain ⟨l,_⟩ := sharp_formula_node_range _ _ h; omega
    · obtain ⟨l,_⟩ := sharp_formula_node_range _ _ h; omega
    · obtain ⟨l,_⟩ := sharp_formula_node_range _ _ g; omega
    · exact hp _ g h
    · obtain ⟨_,ll⟩ := sharp_formula_node_range _ _ g
      obtain ⟨lr,_⟩ := sharp_formula_node_range _ _ h; omega
    · obtain ⟨l,_⟩ := sharp_formula_node_range _ _ g; omega
    · obtain ⟨ll,_⟩ := sharp_formula_node_range _ _ g
      obtain ⟨_,lr⟩ := sharp_formula_node_range _ _ h; omega
    · exact hq _ g h
  | all p hp =>
    simp only [sharpFormulaNodes,List.mem_cons,Prod.mk.injEq] at gN hN
    rcases gN with ⟨ge,gf⟩|g <;> rcases hN with ⟨he,hf⟩|h
    · exact gf.trans hf.symm
    · obtain ⟨l,_⟩ := sharp_formula_node_range _ _ h; omega
    · obtain ⟨l,_⟩ := sharp_formula_node_range _ _ g; omega
    · exact hp _ g h

/-- Every scoped compound node exposes its literal child nodes at the
fixed De Bruijn compiler addresses. -/
theorem sharp_formula_node_children (i : Nat) (f : Formula) (j : Nat) (g : Formula)
    (h : (j,g) ∈ sharpFormulaNodes i f) :
    (∀ p q, g = .imp p q → (j+1,p) ∈ sharpFormulaNodes i f ∧
      (j+1+sharpFormulaSize p,q) ∈ sharpFormulaNodes i f) ∧
    (∀ p, g = .all p → (j+1,p) ∈ sharpFormulaNodes i f) := by
  induction f generalizing i j g with
  | eq a b =>
    simp [sharpFormulaNodes] at h
    obtain ⟨_,rfl⟩ := h
    constructor
    · intro p q e; cases e
    · intro p e; cases e
  | mem a b =>
    simp [sharpFormulaNodes] at h
    obtain ⟨_,rfl⟩ := h
    constructor
    · intro p q e; cases e
    · intro p e; cases e
  | bot =>
    simp [sharpFormulaNodes] at h
    obtain ⟨_,rfl⟩ := h
    constructor
    · intro p q e; cases e
    · intro p e; cases e
  | imp l r hl hr =>
    simp only [sharpFormulaNodes,List.mem_cons,List.mem_append,Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl,rfl⟩|h|h
    · constructor
      · intro p q e
        cases e
        exact ⟨.inr (.inl (sharp_formula_node_root _ _)), .inr (.inr (sharp_formula_node_root _ _))⟩
      · intro p e
        cases e
    · obtain ⟨L,R⟩ := hl _ _ _ h
      exact ⟨fun p q eq => ⟨.inr (.inl (L _ _ eq).1),.inr (.inl (L _ _ eq).2)⟩,
        fun p eq => .inr (.inl (R _ eq))⟩
    · obtain ⟨L,R⟩ := hr _ _ _ h
      exact ⟨fun p q eq => ⟨.inr (.inr (L _ _ eq).1),.inr (.inr (L _ _ eq).2)⟩,
        fun p eq => .inr (.inr (R _ eq))⟩
  | all l hl =>
    simp only [sharpFormulaNodes,List.mem_cons,Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl,rfl⟩|h
    · constructor
      · intro p q e
        cases e
      · intro p e
        cases e
        exact .inr (sharp_formula_node_root _ _)
    · obtain ⟨L,R⟩ := hl _ _ _ h
      exact ⟨fun p q eq => ⟨.inr (L _ _ eq).1,.inr (L _ _ eq).2⟩,
        fun p eq => .inr (R _ eq)⟩

end IU13B2.Dyadic.InternalTree.Loom
