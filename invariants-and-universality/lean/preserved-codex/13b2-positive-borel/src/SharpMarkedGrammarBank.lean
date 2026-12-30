import SharpMarkedRootFrameMatch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

structure SharpGroundGrammarBank (V : ZFCModel.{0}) where
  P : V.obj
  C : V.obj
  K : V.obj
  EL : V.obj
  ER : V.obj
  ML : V.obj
  MR : V.obj
  Mark : V.obj
  Fl : V.obj
  Fr : V.obj
  Body : V.obj
  grammar : sharpLiteralSyntax V P C EL ER ML MR Mark Fl Fr Body
  rank : V.Map K C V.omega
  lower : ∀ c d, V.mem c C → V.mem d C → (V.atPair Fl c d ∨ V.atPair Fr c d ∨ V.atPair Body c d) →
    V.mem (V.app K d) (V.app K c)

def SharpGroundGrammarBank.data (G : SharpGroundGrammarBank V) : V.obj :=
  sharpListSet V [G.P,G.C,G.K,G.EL,G.ER,G.ML,G.MR,G.Mark,G.Fl,G.Fr,G.Body]

theorem sharp_ground_grammar_bank_exists (V : ZFCModel.{0}) : Nonempty (SharpGroundGrammarBank V) := by
  obtain ⟨P,C,K,hP,hK,c,atoms,ops⟩ := sharp_grammar_decoder V V.omega
    (sharpChildrenTags V) (sharpLiteralMasks V)
  obtain ⟨EL,el⟩ := atoms (sharpTag V 0)
  obtain ⟨ER,er⟩ := atoms (sharpTag V 1)
  obtain ⟨ML,ml⟩ := atoms (sharpTag V 2)
  obtain ⟨MR,mr⟩ := atoms (sharpTag V 3)
  obtain ⟨Mark,mark⟩ := atoms (sharpTag V 4)
  obtain ⟨tl,tr,tb⟩ := sharp_child_tags V
  obtain ⟨Fl,fl,rl⟩ := ops _ tl
  obtain ⟨Fr,fr,rr⟩ := ops _ tr
  obtain ⟨Body,bdy,rb⟩ := ops _ tb
  exact ⟨⟨P,C,K,EL,ER,ML,MR,Mark,Fl,Fr,Body,⟨hP,c,el,er,ml,mr,mark,fl,fr,bdy⟩,hK,
    fun c d cc dc h => h.elim (rl _ _ cc dc) (fun h => h.elim (rr _ _ cc dc) (rb _ _ cc dc))⟩⟩

theorem sharp_check_relation_port (M : Presentation O) (g : Generic O S)
    {A B r : V.obj} {P : V.obj → V.obj → Prop} {Q : (extension M g).obj → (extension M g).obj → Prop}
    (h : V.Rel A B r P) (q : ∀ a b, V.mem a A → V.mem b B → (P a b ↔ Q (check M g a) (check M g b))) :
    (extension M g).Rel (check M g A) (check M g B) (check M g r) Q := by
  let j := check M g
  constructor
  · intro z hz
    obtain ⟨w,wr,rfl⟩ := ((extension_spec M g).1 _ _).mp hz
    obtain ⟨a,b,aa,bb,rfl⟩ := h.1 _ wr
    exact ⟨j a,j b,(sharp_ground_membership M g _ _).mpr aa,
      (sharp_ground_membership M g _ _).mpr bb,sharp_check_ordered M g _ _⟩
  · intro a b aa bb
    obtain ⟨a',aA,rfl⟩ := ((extension_spec M g).1 _ _).mp aa
    obtain ⟨b',bB,rfl⟩ := ((extension_spec M g).1 _ _).mp bb
    exact (old_edge M g _ _ _).trans ((h.2 _ _ aA bB).trans (q _ _ aA bB))

theorem SharpGroundGrammarBank.code_shape (G : SharpGroundGrammarBank V)
    {x : V.obj} (h : V.mem x G.C) :
    ∃ e k i, V.mem i V.omega ∧ x = V.ordered (V.ordered e k) i := by
  obtain ⟨e,k,i,_,_,iw,eq,_,_⟩ := (G.grammar.2.1 x).mp h
  exact ⟨e,k,i,iw,eq⟩

theorem sharp_checked_bank_atom (M : Presentation O) (g : Generic O S) (G : SharpGroundGrammarBank V)
    (t : Nat) {F : V.obj} (r : V.Rel G.C V.omega F (sharpRootRead V (sharpTag V t))) :
    (extension M g).Rel (check M g G.C) (extension M g).omega (check M g F)
      (sharpRootRead (extension M g) (sharpTag (extension M g) t)) := by
  let E := extension M g
  let j := check M g
  change E.Rel (j G.C) (j V.omega) (j F) _
  apply sharp_check_relation_port M g r
  intro a b ac _
  obtain ⟨e,k,i,_,rfl⟩ := G.code_shape ac
  rw [sharp_check_ordered M g,sharp_check_ordered M g]
  exact (sharp_literal_root_read V _ _ _ _ _).trans ((sharp_check_tag_at M g _ _ _ _).symm.trans
    (sharp_ground_tag M g t ▸ (sharp_literal_root_read E _ _ _ _ _).symm))

theorem sharp_checked_bank_child (M : Presentation O) (g : Generic O S) (G : SharpGroundGrammarBank V)
    (t : Nat) {F : V.obj} (r : V.Rel G.C G.C F (sharpChildRead V (sharpTag V t))) :
    (extension M g).Rel (check M g G.C) (check M g G.C) (check M g F)
      (sharpChildRead (extension M g) (sharpTag (extension M g) t)) := by
  let E := extension M g
  let j := check M g
  apply sharp_check_relation_port M g r
  intro a b ac bc
  obtain ⟨e,k,i,_,rfl⟩ := G.code_shape ac
  obtain ⟨d,l,w,_,rfl⟩ := G.code_shape bc
  rw [sharp_check_ordered M g,sharp_check_ordered M g,sharp_check_ordered M g,sharp_check_ordered M g]
  refine (sharp_literal_child_read V _ _ _ _ _).trans (Iff.trans ?_
    (sharp_literal_child_read E (j e) (j k) (j i) (sharpTag E t) (E.ordered (E.ordered (j d) (j l)) (j w))).symm)
  have lift (a b c : V.obj) : j (V.ordered (V.ordered a b) c) = E.ordered (E.ordered (j a) (j b)) (j c) :=
    (sharp_check_ordered M g _ _).trans (congrArg (fun x => E.ordered x (j c)) (sharp_check_ordered M g a b))
  constructor
  · rintro ⟨v,eq,h⟩
    exact ⟨j v,(lift d l w).symm.trans ((congrArg j eq).trans (lift e k v)),
      sharp_ground_tag M g t ▸ (sharp_check_tag_at M g _ _ _ _).mpr h⟩
  · rintro ⟨v,e',h⟩
    obtain ⟨ek,rfl⟩ := ordered_inj (M := E) e'
    obtain ⟨de,lk⟩ := ordered_inj (M := E) ek
    have rde := (extension_spec M g).2.1 de
    have rlk := (extension_spec M g).2.1 lk
    subst d l
    exact ⟨w,rfl,(sharp_check_tag_at M g _ _ _ _).mp ((sharp_ground_tag M g t).symm ▸ h)⟩

end IU13B2.Dyadic.InternalTree.Loom
