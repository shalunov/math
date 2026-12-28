import SharpPrefixEdges
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {Codes E D U n : V.obj}

/-- Fixed code's atoms use only indices below the actual internal bound. -/
def sharpAtomBound (V : ZFCModel.{0}) (EqL EqR MemL MemR Mark c n : V.obj) : Prop :=
  ∀ i, V.atPair EqL c i ∨ V.atPair EqR c i ∨ V.atPair MemL c i ∨
    V.atPair MemR c i ∨ V.atPair Mark c i → V.mem i n

theorem sharp_atomic_prefix {EqL EqR MemL MemR Mark Par c a b : V.obj}
    (bound : sharpAtomBound V EqL EqR MemL MemR Mark c n)
    (prev : sharpAssignmentAgree V n a b) :
    sharpAtomic V EqL EqR MemL MemR Mark Par c a ↔
      sharpAtomic V EqL EqR MemL MemR Mark Par c b := by
  have forward (g h : V.obj) (agree : sharpAssignmentAgree V n g h)
      (p : sharpAtomic V EqL EqR MemL MemR Mark Par c g) :
      sharpAtomic V EqL EqR MemL MemR Mark Par c h := by
    rcases p with ⟨i,j,x,li,rj,gi,gj⟩|⟨i,j,x,y,li,rj,gi,gj,e⟩|⟨i,x,m,gi,e⟩
    · exact .inl ⟨i,j,x,li,rj,(agree _ _ (bound _ (.inl li))).mp gi,
        (agree _ _ (bound _ (.inr (.inl rj)))).mp gj⟩
    · exact .inr (.inl ⟨i,j,x,y,li,rj,(agree _ _ (bound _ (.inr (.inr (.inl li))))).mp gi,
        (agree _ _ (bound _ (.inr (.inr (.inr (.inl rj)))))).mp gj,e⟩)
    · exact .inr (.inr ⟨i,x,m,(agree _ _ (bound _ (.inr (.inr (.inr (.inr m)))))).mp gi,e⟩)
  exact ⟨forward a b prev,forward b a (fun i y hi => (prev i y hi).symm)⟩

/-- Literal internal Tarski truth is independent of the assignment
beyond the specified finite bound on all atomic operand codes.
Arbitrary quantified values are matched by actual in-model assignment
updates, not by a metalevel assignment substitution. -/
theorem sharp_bounded_formula_truth {EqL EqR MemL MemR Mark Par Fl Fr Bdy A L R Q H K S : V.obj}
    (env : ∀ a, V.mem a E ↔ V.Map a V.omega U) (nodes : V.Product Codes E D)
    (rank : V.Map K D V.omega) (children : sharpChildren V D K L R H)
    (hS : ∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V A L R Q H S p)
    (hA : ∀ p, V.mem p A ↔ V.mem p D ∧
      ∃ c g, p = V.ordered c g ∧ sharpAtomic V EqL EqR MemL MemR Mark Par c g)
    (hQ : ∀ p, V.mem p Q ↔ V.mem p D ∧ ∃ c g j, p = V.ordered c g ∧ V.atPair Bdy c j)
    (hL : V.Rel D D L (fun p q => ∃ c c' e,
      p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair Fl c c'))
    (hR : V.Rel D D R (fun p q => ∃ c c' e,
      p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair Fr c c'))
    (hH : ∀ p q, V.mem p D → V.mem q D →
      (V.atPair H p q ↔ ∃ c c' e t x, p = V.ordered c e ∧ q = V.ordered c' t ∧
        V.atPair Bdy c c' ∧ V.mem x U ∧ sharpAssignmentPush V e t x))
    (hn : V.mem n V.omega)
    (bounded : ∀ c, V.mem c Codes → sharpAtomBound V EqL EqR MemL MemR Mark c n) :
    ∀ p q, V.mem p D → V.mem q D → sharpSameCodePrefix V n p q → (V.mem p S ↔ V.mem q S) := by
  obtain ⟨B,rel⟩ := sharp_prefix_relation V D n
  have cover (p q : V.obj) (b : V.atPair B p q) := sharp_rel_bound rel p q b
  have atom (p q : V.obj) (b : V.atPair B p q) : V.mem p A ↔ V.mem q A := by
    have forward (p q : V.obj) (b : V.atPair B p q) (xp : V.mem p A) : V.mem q A := by
      obtain ⟨dp,dq⟩ := cover p q b
      obtain ⟨c,g,h,ep,eq,a⟩ := (rel.2 p q dp dq).mp b
      obtain ⟨_,c',g',ep',t⟩ := (hA _).mp xp
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (ep.symm.trans ep')
      obtain ⟨d,e,dc,_,ed⟩ := (nodes _).mp dp
      obtain ⟨cd,_⟩ := ordered_inj (M := V) (ep.symm.trans ed)
      exact (hA q).mpr ⟨dq,c,h,eq,(sharp_atomic_prefix (bounded c (cd.symm ▸ dc)) a).mp t⟩
    exact ⟨forward p q b,forward q p (sharp_prefix_edge_symm rel p q b)⟩
  have quant (p q : V.obj) (b : V.atPair B p q) : V.mem p Q ↔ V.mem q Q := by
    have forward (p q : V.obj) (b : V.atPair B p q) (xp : V.mem p Q) : V.mem q Q := by
      obtain ⟨dp,dq⟩ := cover p q b
      obtain ⟨c,g,h,ep,eq,_⟩ := (rel.2 p q dp dq).mp b
      obtain ⟨_,c',g',j,ep',t⟩ := (hQ _).mp xp
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (ep.symm.trans ep')
      exact (hQ q).mpr ⟨dq,c,h,j,eq,t⟩
    exact ⟨forward p q b,forward q p (sharp_prefix_edge_symm rel p q b)⟩
  have hclip (p q : V.obj) (dp : V.mem p D) (e : V.atPair H p q) : V.mem q D :=
    (children p q dp (.inr (.inr e))).1
  have qw : sharpEdgeMatch V B H :=
    sharp_prefix_quantifier_match env nodes rel hn hclip hH
  have all := sharp_truth_bisim rank children hS cover atom quant
    (sharp_prefix_binary_match nodes rel hL) (sharp_prefix_binary_match nodes rel hR) qw
  exact fun p q dp dq b => all p q ((rel.2 p q dp dq).mpr b)

end IU13B2.Dyadic.InternalTree.Loom
