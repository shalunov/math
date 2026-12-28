import SharpGrammarEdges
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Literal tags represented by actual naturals of the model. -/
def sharpTag (V : ZFCModel.{0}) : Nat → V.obj
  | 0 => V.empty
  | n+1 => V.succ (sharpTag V n)

def sharpChildrenTags (V : ZFCModel.{0}) :=
  V.sUnion (V.pair (V.pair (sharpTag V 5) (sharpTag V 6)) (V.singleton (sharpTag V 7)))

/-- The six literal grammar profiles. Equality and membership each use
two index slots, marked predicate and ∀ one, implication two, false none. -/
def sharpLiteralMasks (V : ZFCModel.{0}) :=
  V.sUnion (V.sUnion (V.pair
    (V.pair (V.pair V.empty (V.pair (sharpTag V 0) (sharpTag V 1)))
      (V.pair (V.pair (sharpTag V 2) (sharpTag V 3)) (V.singleton (sharpTag V 4))))
    (V.singleton (V.pair (V.pair (sharpTag V 5) (sharpTag V 6)) (V.singleton (sharpTag V 7))))))

theorem sharp_child_tags (V : ZFCModel.{0}) :
    V.mem (sharpTag V 5) (sharpChildrenTags V) ∧
    V.mem (sharpTag V 6) (sharpChildrenTags V) ∧
    V.mem (sharpTag V 7) (sharpChildrenTags V) := by
  refine ⟨?_,?_,?_⟩
  · exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
  · exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
      (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
  · exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

/-- Actual internal syntax stock and Def successor with the six
literal grammar profiles and distinguished parameter predicate.
All code records, evaluation tables and collected definable subsets
are sets in the same original (possibly nonstandard) model. -/
theorem sharp_literal_def_step (V : ZFCModel.{0}) (U Par : V.obj) :
    ∃ P Codes K EqL EqR MemL MemR Mark Fl Fr Bdy E D A L R Q H Entry S T W,
      V.Product V.omega V.omega P ∧ V.Map K Codes V.omega ∧
      (∀ c, V.mem c Codes ↔ ∃ e k i, V.Map e V.omega (V.power P) ∧
        V.Map k V.omega V.omega ∧ V.mem i V.omega ∧ c = V.ordered (V.ordered e k) i ∧
        sharpParserRanks V (sharpChildrenTags V) e k ∧ sharpCodeGrammar V V.omega (sharpLiteralMasks V) e) ∧
      V.Rel Codes V.omega EqL (sharpRootRead V (sharpTag V 0)) ∧
      V.Rel Codes V.omega EqR (sharpRootRead V (sharpTag V 1)) ∧
      V.Rel Codes V.omega MemL (sharpRootRead V (sharpTag V 2)) ∧
      V.Rel Codes V.omega MemR (sharpRootRead V (sharpTag V 3)) ∧
      V.Rel Codes V.omega Mark (sharpRootRead V (sharpTag V 4)) ∧
      V.Rel Codes Codes Fl (sharpChildRead V (sharpTag V 5)) ∧
      V.Rel Codes Codes Fr (sharpChildRead V (sharpTag V 6)) ∧
      V.Rel Codes Codes Bdy (sharpChildRead V (sharpTag V 7)) ∧
      (∀ g, V.mem g E ↔ V.Map g V.omega U) ∧ V.Product Codes E D ∧
      (∀ p, V.mem p A ↔ V.mem p D ∧
        ∃ c g, p = V.ordered c g ∧ sharpAtomic V EqL EqR MemL MemR Mark Par c g) ∧
      (∀ p q, V.mem p D → V.mem q D →
        (V.atPair H p q ↔ ∃ c c' e t x, p = V.ordered c e ∧ q = V.ordered c' t ∧
          V.atPair Bdy c c' ∧ V.mem x U ∧ sharpAssignmentPush V e t x)) ∧
      (∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V A L R Q H S p) ∧
      (∀ i x, V.mem i D → V.mem x U →
        (V.atPair T i x ↔ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S)) ∧
      (∀ B, V.mem B W ↔ ∃ i, V.mem i D ∧ ∀ x, V.mem x B ↔
        V.mem x U ∧ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S) := by
  obtain ⟨P,Codes,K,p,k,c,atoms,ops⟩ := sharp_grammar_decoder V V.omega
    (sharpChildrenTags V) (sharpLiteralMasks V)
  obtain ⟨EqL,el⟩ := atoms (sharpTag V 0)
  obtain ⟨EqR,er⟩ := atoms (sharpTag V 1)
  obtain ⟨MemL,ml⟩ := atoms (sharpTag V 2)
  obtain ⟨MemR,mr⟩ := atoms (sharpTag V 3)
  obtain ⟨Mark,a⟩ := atoms (sharpTag V 4)
  obtain ⟨fl,fr,bdy⟩ := sharp_child_tags V
  obtain ⟨Fl,fls,dfl⟩ := ops _ fl
  obtain ⟨Fr,frs,dfr⟩ := ops _ fr
  obtain ⟨Bdy,bs,db⟩ := ops _ bdy
  have less (i j : V.obj) (hi : V.mem i Codes) (hj : V.mem j Codes)
      (e : V.atPair Fl i j ∨ V.atPair Fr i j ∨ V.atPair Bdy i j) :
      V.mem (V.app K j) (V.app K i) := by
    rcases e with e|e|e
    · exact dfl i j hi hj e
    · exact dfr i j hi hj e
    · exact db i j hi hj e
  obtain ⟨E,D,_,A,L,R,Q,H,Entry,S,T,W,env,nodes,_,_,ha,_,_,_,hH,_,hs,_,ht,hw⟩ :=
    sharp_parsed_def_step U Codes K EqL EqR MemL MemR Mark Par Fl Fr Bdy k less
  exact ⟨P,Codes,K,EqL,EqR,MemL,MemR,Mark,Fl,Fr,Bdy,E,D,A,L,R,Q,H,Entry,S,T,W,
    p,k,c,el,er,ml,mr,a,fls,frs,bs,env,nodes,ha,hH,hs,ht,hw⟩

end IU13B2.Dyadic.InternalTree.Loom
