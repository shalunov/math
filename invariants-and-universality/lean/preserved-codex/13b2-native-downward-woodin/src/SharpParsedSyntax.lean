import SharpEntryGraph
import SharpAtomicGraph
import SharpSyntaxDef
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U Codes K : V.obj}

/-- Produce a bounded actual internal child relation. -/
theorem sharp_bounded_lift (D F : V.obj) :
    ∃ L, V.Rel D D L (fun p q => ∃ c c' e,
      p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair F c c') := by
  obtain ⟨L,hL⟩ := V.relate D D (V.env F)
    (fun s => ∃ c c' e, s 0 = V.ordered c e ∧ s 1 = V.ordered c' e ∧ V.atPair (s 2) c c')
    (by int16410)
  exact ⟨L,hL⟩

theorem sharp_rel_bound {D L : V.obj} {P : V.obj → V.obj → Prop}
    (rel : V.Rel D D L P) (p q : V.obj) (e : V.atPair L p q) :
    V.mem p D ∧ V.mem q D := by
  obtain ⟨a,b,ha,hb,eq⟩ := rel.1 _ e
  obtain ⟨rp,rq⟩ := ordered_inj (M := V) eq
  exact ⟨rp.symm ▸ ha,rq.symm ▸ hb⟩

/-- Transport the rank decrease of the decoded syntax graph through
actual assignment products, then construct one real internal truth
table and one real internal Def successor on that decoded language. -/
theorem sharp_parsed_def_step (U Codes K EqL EqR MemL MemR Mark Par Fl Fr Bdy : V.obj)
    (rk : V.Map K Codes V.omega)
    (decrease : ∀ c c', V.mem c Codes → V.mem c' Codes →
      (V.atPair Fl c c' ∨ V.atPair Fr c c' ∨ V.atPair Bdy c c') →
      V.mem (V.app K c') (V.app K c)) :
    ∃ E D Rank A L R Q H Entry S T W,
      (∀ g, V.mem g E ↔ V.Map g V.omega U) ∧ V.Product Codes E D ∧
      V.Map Rank D V.omega ∧ sharpChildren V D Rank L R H ∧
      (∀ p, V.mem p A ↔ V.mem p D ∧
        (∃ c g, p = V.ordered c g ∧ sharpAtomic V EqL EqR MemL MemR Mark Par c g)) ∧
      (∀ p, V.mem p Q ↔ V.mem p D ∧ (∃ c g b, p = V.ordered c g ∧ V.atPair Bdy c b)) ∧
      V.Rel D D L (fun p q => ∃ c c' e,
        p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair Fl c c') ∧
      V.Rel D D R (fun p q => ∃ c c' e,
        p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair Fr c c') ∧
      (∀ p q, V.mem p D → V.mem q D →
        (V.atPair H p q ↔ ∃ c c' e t x, p = V.ordered c e ∧ q = V.ordered c' t ∧
          V.atPair Bdy c c' ∧ V.mem x U ∧ sharpAssignmentPush V e t x)) ∧
      (∀ i x d, V.mem i D → V.mem x U → V.mem d D →
        (V.atPair Entry (V.ordered i x) d ↔ ∃ c g t, i = V.ordered c g ∧
          d = V.ordered c t ∧ sharpAssignmentPush V g t x)) ∧
      (∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V A L R Q H S p) ∧
      (∀ i x, V.mem i D → V.mem x U → ∃ d, V.mem d D ∧
        V.atPair Entry (V.ordered i x) d ∧
        ∀ d', V.atPair Entry (V.ordered i x) d' → d' = d) ∧
      (∀ i x, V.mem i D → V.mem x U →
        (V.atPair T i x ↔ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S)) ∧
      (∀ B, V.mem B W ↔ ∃ i, V.mem i D ∧ ∀ x, V.mem x B ↔
        V.mem x U ∧ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S) := by
  obtain ⟨E,D,Rank,env,nodes,rank,read⟩ := sharp_evaluation_domain (U := U) rk
  obtain ⟨A,ha⟩ := sharp_atomic_graph V D EqL EqR MemL MemR Mark Par
  obtain ⟨Q,hq⟩ := sharp_quantifier_mask V D Bdy
  obtain ⟨L,hL⟩ := sharp_bounded_lift D Fl
  obtain ⟨R,hR⟩ := sharp_bounded_lift D Fr
  obtain ⟨H,hH,readH,_⟩ := sharp_quantifier_graph (F := Bdy) env nodes
  obtain ⟨Entry,entry,entries⟩ := sharp_entry_graph env nodes
  have rm (c g p : V.obj) (hp : V.mem p D) (e : p = V.ordered c g) :
      V.mem c Codes ∧ V.app Rank p = V.app K c := by
    obtain ⟨b,t,hb,ht,eq⟩ := (nodes _).mp hp
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans eq)
    exact ⟨hb,e.symm ▸ read c g hb ht⟩
  have lower (p q c c' g t : V.obj) (hp : V.mem p D) (hq : V.mem q D)
      (e : p = V.ordered c g) (e' : q = V.ordered c' t)
      (edge : V.atPair Fl c c' ∨ V.atPair Fr c c' ∨ V.atPair Bdy c c') :
      V.mem q D ∧ V.mem (V.app Rank q) (V.app Rank p) := by
    obtain ⟨hc,hp'⟩ := rm c g p hp e
    obtain ⟨hc',hq'⟩ := rm c' t q hq e'
    rw [hp',hq']
    exact ⟨hq,decrease c c' hc hc' edge⟩
  have children : sharpChildren V D Rank L R H := by
    intro p q hp e
    rcases e with l|r|h
    · have hq := (sharp_rel_bound hL p q l).2
      obtain ⟨c,c',g,a,b,f⟩ := (hL.2 p q hp hq).mp l
      exact lower p q c c' g g hp hq a b (.inl f)
    · have hq := (sharp_rel_bound hR p q r).2
      obtain ⟨c,c',g,a,b,f⟩ := (hR.2 p q hp hq).mp r
      exact lower p q c c' g g hp hq a b (.inr (.inl f))
    · have hq := (hH p q h).2
      obtain ⟨c,c',g,t,_,a,b,f,_,_⟩ := (readH p q hp hq).mp h
      exact lower p q c c' g t hp hq a b (.inr (.inr f))
  obtain ⟨S,T,W,s,t,w⟩ := sharp_def_step_from_ranked_syntax U D Entry
    (A := A) (Q := Q) rank children
  exact ⟨E,D,Rank,A,L,R,Q,H,Entry,S,T,W,env,nodes,rank,children,ha,hq,hL,hR,readH,entry,s,entries,t,w⟩

end IU13B2.Dyadic.InternalTree.Loom
