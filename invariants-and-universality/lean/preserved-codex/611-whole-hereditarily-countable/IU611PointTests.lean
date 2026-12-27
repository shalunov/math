import IU611GenericPacket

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

def Pairs (M : Sets.{u}) (c p : M.obj) :=
  ∀ i, M.mem i p → ∃ x y, M.mem x c ∧ M.mem y c ∧ i = M.ordered x y

omit z in
theorem Pairs.sub (h : Pairs M c a) (e : M.sub p a) : Pairs M c p :=
  fun _ m => h _ (e _ m)

theorem Pairs.get (h : Pairs M c a) (e : M.atPair a x y) : M.mem x c ∧ M.mem y c := by
  obtain ⟨_,_,u,v,k⟩ := h _ e
  obtain ⟨rfl,rfl⟩ := orderedEq.mp k
  exact ⟨u,v⟩

theorem zipUnique (m : M.Map x M.omega M.two) (l : M.Map y M.omega M.two)
    (a : Zip M x y p) (b : Zip M x y q) : p = q := by
  apply graphExt (graph a.1) (graph b.1)
  intro i hi
  have u := (m.2 _ hi).2
  have v := (l.2 _ hi).2
  exact (a.2 _ _ _ _ u v (a.1.2 _ hi).2).unique (b.2 _ _ _ _ u v (b.1.2 _ hi).2)

def NodeFormula (M : Sets.{u}) (u s z : M.obj) :=
  ∃ x y w d t l f n v, z = M.ordered x y ∧ Zip M x y w ∧
    M.Ordinal d ∧ TreeParameter M u d t l f n ∧ GraphOn M f l ∧
    (IU611.F.evaluationClause.holds M.mem (push v (push w (IU611.F.treeEnv M M.empty d t l f n)))) ∧
    M.mem s v

def NodeTest (M : Sets.{u}) (d t l f n s z : M.obj) :=
  ∃ x y w v, z = M.ordered x y ∧ Zip M x y w ∧ Evaluation M d t l f n w v ∧ M.mem s v

theorem pureNode {E : Frame M α} {a s p : α → M.obj} (ha : Var E a)
    (hs : Var E s) (hp : Var E p) : Pure E (fun i => NodeFormula M (a i) (s i) (p i)) := by
  unfold NodeFormula
  repeat' first | apply Pure.zip | apply Pure.treeParameter | apply Pure.evalClause |
    apply Pure.graph | pureStep

theorem nodeIff (co : ReadsGraph M c r u d t l f n) :
    NodeFormula M u s a ↔ NodeTest M d t l f n s a := by
  have tr := co.2.2
  have gr := tr.2.2.2.2.2.2.2.1
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,e,k,o,h,g,p,m⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := co.2.1.tree.unique tr.1 o h
    exact ⟨_,_,_,_,e,k,(F.evaluationH g).mp p,m⟩
  rintro ⟨_,_,_,_,e,k,p,m⟩
  exact ⟨_,_,_,_,_,_,_,_,_,e,k,tr.1,co.2.1.tree,gr,(F.evaluationH gr).mpr p,m⟩

theorem nodeTrue (hc : Cantor M c) (hx : M.mem x c) (hy : M.mem y c)
    (tr : SyntaxTree M d t l f n) (h : Zip M x y w) (e : Evaluation M d t l f n w v) :
    NodeTest M d t l f n s (M.ordered x y) ↔ M.mem s v := by
  refine ⟨?_,fun m => ⟨_,_,_,_,rfl,h,e,m⟩⟩
  rintro ⟨_,_,_,_,b,k,p,m⟩
  obtain ⟨rfl,rfl⟩ := orderedEq.mp b
  obtain rfl := zipUnique ((hc _).mp hx) ((hc _).mp hy) h k
  obtain rfl := evaluationUnique tr e p
  exact m

theorem nodeCut (co : ReadsGraph M c r u d t l f n)
    (ou : OD M w w u) (hs : M.mem s t) (op : OD M w w p) :
    ∃ b, OD M w w b ∧ ∀ z, M.mem z b ↔ M.mem z p ∧ ¬ NodeTest M d t l f n s z := by
  have tr := co.2.2
  have gr := tr.2.2.2.2.2.2.2.1
  obtain ⟨b,k⟩ := separate p (P:=fun z => ¬ NodeTest M d t l f n s z)
    (by unfold NodeTest;repeat' first | apply L.D.zip | apply L.D.treeEval (g:=fun _ => gr) | foStep)
  refine ⟨b,?_,k⟩
  apply odFromThree op ou (expressOD w w (wordExpress tr.1 (tr.2.2.1 _ hs)))
    (P:=fun p u s b => ∀ z, M.mem z b ↔ M.mem z p ∧ ¬ NodeFormula M u s z)
  · intro α E P U S B hp hu hs hb;repeat' first | apply pureNode | pureStep
  have q (z) : M.mem z b ↔ M.mem z p ∧ ¬ NodeFormula M u s z := by rw [nodeIff co,k]
  exact fun x => ⟨fun h => z.ext _ _ (fun i => (h i).trans (q i).symm),fun e => e.symm ▸ q⟩

end IU611.Fusion
