import IU611PointOpens

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Point (M : Sets.{u}) (d t l f n g b s : M.obj) :=
  ∀ p x y w v, M.mem p g → M.atPair p x y → Zip M x y w → Evaluation M d t l f n w v →
    (M.mem s v ↔ ∃ q, M.mem q g ∧ M.sub q p ∧ M.atPair q x y ∧ M.atPair b s q)

theorem pointNeg (hc : Cantor M c) (pa : Pairs M c a) (co : Conditions M u a g)
    (code : ReadsGraph M c r B d t l f n) (ou : OD M u u B) (hp : M.mem p g) (e : M.atPair p x y)
    (zip : Zip M x y w) (ev : Evaluation M d t l f n w v) (hs : M.mem s t)
    (ih : Point M d t l f n g b s) :
    ¬ M.mem s v ↔ ∃ q, M.mem q g ∧ M.sub q p ∧ M.atPair q x y ∧ Opposes M g q (M.atPair b s) := by
  constructor
  · intro ne
    obtain ⟨sub,_,op⟩ := (co _).mp hp
    obtain ⟨hx,hy⟩ := (pa.sub sub).get e
    obtain ⟨q,oq,h⟩ := nodeCut code ou hs op
    have qxy := (h _).mpr ⟨e,fun k => ne ((nodeTrue hc hx hy code.2.2 zip ev).mp k)⟩
    have qp : M.sub q p := fun _ m => ((h _).mp m).1
    refine ⟨q,(co _).mpr ⟨fun _ m => sub _ (qp _ m),fun v => z.empty_spec _ (v ▸ qxy),oq⟩,
      qp,qxy,?_⟩
    intro i hi iq j hj ij val'
    obtain ⟨y',k,_⟩ := z.foundation _ ((co _).mp hi).2.1
    obtain ⟨x',y',mx,my,rfl⟩ := pa _ (((co _).mp hi).1 _ k)
    obtain ⟨w',a'⟩ := zipExists ((hc _).mp mx) ((hc _).mp my)
    obtain ⟨v',ev'⟩ := evaluationExists code.2.2 w'
    have eval := (ih _ _ _ _ _ hj (ij _ k) a' ev').mpr ⟨_,hj,fun _ r => r,ij _ k,val'⟩
    exact ((h _).mp (iq _ k)).2 ⟨_,_,_,_,rfl,a',ev',eval⟩
  rintro ⟨q,hq,_,qxy,opp⟩ val'
  obtain ⟨_,hk,k,_,e⟩ := (ih _ _ _ _ _ hq qxy zip ev).mp val'
  exact opp _ hk k _ hk (fun _ e => e) e

theorem pointStep (hc : Cantor M c) (pa : Pairs M c a) (co : Conditions M u a g)
    (code : ReadsGraph M c r B d t l f n) (ou : OD M u u B) (tab : Table M d t l f n g t b)
    (hs : M.mem s t) (ih : ∀ i, M.mem i t → Child M d s i → Point M d t l f n g b i) :
    Point M d t l f n g b s := by
  intro p x y w v hp e zip ev
  have gr := code.2.2.2.2.2.2.2.2.2.1
  rw [ev.2 _ hs]
  constructor
  · rintro (⟨hl,v⟩|⟨hn,i,hi,k,v⟩|⟨hl,hn,i,hi,k,v⟩)
    · obtain ⟨_,hq,l,b,o⟩ := (pointLeaf hc pa co hp e zip
        (code.2.2.2.2.2.2.2.2.2.2.1 _ hl).1).mp v
      exact ⟨_,hq,l,b,((tab.2 _ hs).2 _ hq).mpr (.inl ⟨hl,_,gr.2 _ hl,o⟩)⟩
    · obtain ⟨_,hq,l,b,o⟩ := (pointNeg hc pa co code ou hp e zip ev hi (ih _ hi k)).mp v
      exact ⟨_,hq,l,b,((tab.2 _ hs).2 _ hq).mpr (.inr (.inl ⟨hn,_,hi,k,o⟩))⟩
    obtain ⟨_,hq,l,b,o⟩ := (ih _ hi k _ _ _ _ _ hp e zip ev).mp v
    exact ⟨_,hq,l,b,((tab.2 _ hs).2 _ hq).mpr (.inr (.inr ⟨hl,hn,_,hi,k,o⟩))⟩
  rintro ⟨q,hq,l,b',o⟩
  rcases ((tab.2 _ hs).2 _ hq).mp o with ⟨hl,_,k,opp⟩|⟨hn,i,hi,k,opp⟩|⟨hl,hn,i,hi,k,y⟩
  · rw [(val gr k).2] at opp
    exact .inl ⟨hl,(pointLeaf hc pa co hp e zip
        (code.2.2.2.2.2.2.2.2.2.2.1 _ hl).1).mpr ⟨_,hq,l,b',opp⟩⟩
  · exact .inr (.inl ⟨hn,_,hi,k,(pointNeg hc pa co code ou hp e zip ev hi
      (ih _ hi k)).mpr ⟨_,hq,l,b',opp⟩⟩)
  exact .inr (.inr ⟨hl,hn,_,hi,k,(ih _ hi k _ _ _ _ _ hp e zip ev).mpr ⟨_,hq,l,b',y⟩⟩)

theorem pointAll (hc : Cantor M c) (pa : Pairs M c a) (co : Conditions M u a g)
    (code : ReadsGraph M c r B d t l f n) (ou : OD M u u B) (tab : Table M d t l f n g t b) :
    ∀ s, M.mem s t → Point M d t l f n g b s := by
  have gr := code.2.2.2.2.2.2.2.2.2.1
  refine treeProof code.2.2 (P:=Point M d t l f n g b) ?_
    (fun _ hs => pointStep hc pa co code ou tab hs)
  unfold Point
  repeat' first | apply L.D.zip | apply L.D.treeEval (g:=fun _ => gr) | foStep

end IU611.Fusion
