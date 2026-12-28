import SharpDefRebuildUnique
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Literal marked Def relation for a fixed decoded language, allowing a fresh
rebuild of the whole assignment product, ranks, and internal truth graph. -/
def sharpDecodedDef (V : ZFCModel.{0}) (U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W : V.obj) : Prop :=
    ∃ E D Rank A L R Q H Entry S T,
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
        V.mem x U ∧ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S)

variable {V : ZFCModel.{0}}
variable {U Codes K EqL EqR MemL MemR Mark Par Fl Fr Bdy : V.obj}

theorem sharp_decoded_def_exists_unique
    (rk : V.Map K Codes V.omega)
    (decrease : ∀ c c', V.mem c Codes → V.mem c' Codes →
      (V.atPair Fl c c' ∨ V.atPair Fr c c' ∨ V.atPair Bdy c c') →
      V.mem (V.app K c') (V.app K c)) :
    ∃ W, sharpDecodedDef V U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W ∧
      ∀ W', sharpDecodedDef V U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W' → W' = W := by
  obtain ⟨E,D,Rank,A,L,R,Q,H,Entry,S,T,W,g,p,rk,ch,a,q,l,r,h,b,s,exists_entry,cols,w⟩ :=
    sharp_parsed_def_step U Codes K EqL EqR MemL MemR Mark Par Fl Fr Bdy rk decrease
  refine ⟨W,⟨E,D,Rank,A,L,R,Q,H,Entry,S,T,g,p,rk,ch,a,q,l,r,h,b,s,exists_entry,cols,w⟩,?_⟩
  intro W' run
  unfold sharpDecodedDef at run
  obtain ⟨E',D',Rank',A',L',R',Q',H',Entry',S',T',g',p',rk',ch',a',q',l',r',h',b',s',_,_,w'⟩ := run
  have ge : E' = E := V.laws.ext E' E fun x => (g' x).trans (g x).symm
  subst E'
  have pe : D' = D := V.laws.ext D' D fun x => (p' x).trans (p x).symm
  subst D'
  exact sharp_def_rebuild_unique rk' ch' ch
    (fun i _ => (a' i).trans (a i).symm)
    (fun i _ => (q' i).trans (q i).symm)
    (fun i j hi hj => (l'.2 i j hi hj).trans (l.2 i j hi hj).symm)
    (fun i j hi hj => (r'.2 i j hi hj).trans (r.2 i j hi hj).symm)
    (fun i j hi hj => (h' i j hi hj).trans (h i j hi hj).symm)
    (fun i x d hi hx hd => (b' i x d hi hx hd).trans (b i x d hi hx hd).symm)
    s' s w' w

end IU13B2.Dyadic.InternalTree.Loom
