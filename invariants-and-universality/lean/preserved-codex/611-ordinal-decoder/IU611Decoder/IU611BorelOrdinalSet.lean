import IU611OrdinalTags

/-! An actual ordinal-set parameter for a full internal infinity-Borel
tree. This records all nodes, leaf flags, labels, complements and the
alphabet, including when it is uncountable. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

variable {u : M.obj}

def Archive (M : Sets.{u}) (u a : M.obj) :=
  Ordinals M u ∧ ∀ x, M.mem x a ↔ ∃ i, M.mem i u ∧ Interpret M i x

theorem archiveExists (h : ∀ x, M.mem x a → Expressible M x) :
    ∃ u, Archive M u a := by
  let R := fun x i => M.Ordinal i ∧ Interpret M i x ∧ ∀ j, M.mem j i → ¬ Interpret M j x
  have tot (x) (hx : M.mem x a) : ∃ i, R x i ∧ ∀ j, R x j → j = i := by
    obtain ⟨i,o,e,l⟩ := leastOrd (P:=fun i => Interpret M i x)
      (by apply D.interpret <;> fo) (h _ hx)
    exact ⟨_,⟨o,e,l⟩,fun _ k => leastUnique k.1 o k.2.1 e k.2.2 l⟩
  obtain ⟨u,hu⟩ := replace a (R:=R)
    (by unfold R;repeat' first | apply D.interpret | foStep) tot
  refine ⟨u,?_,fun x => ?_⟩
  · intro i hi
    obtain ⟨_,_,o,_⟩ := (hu _).mp hi
    exact o
  constructor
  · intro hx
    obtain ⟨_,e,_⟩ := tot _ hx
    exact ⟨_,(hu _).mpr ⟨_,hx,e⟩,e.2.1⟩
  rintro ⟨_,hi,k⟩
  obtain ⟨_,hx,_,e,_⟩ := (hu _).mp hi
  exact e.unique k ▸ hx

theorem Archive.unique (h : Archive M u a) (k : Archive M u b) : a = b :=
  z.ext _ _ (fun x => (h.2 x).trans (k.2 x).symm)

theorem wordExpress (o : M.Ordinal d) (h : Word M d s) : Expressible M s := by
  obtain ⟨n,hn,m⟩ := h
  have w : OrdList M n s := by
    refine ⟨graph m,fun i x e => ?_⟩
    obtain ⟨hi,rfl⟩ := val (graph m) e
    exact memberOrd o (m.2 _ hi).1
  exact w.express hn

def TreeParameter (M : Sets.{u}) (u d t l f n : M.obj) :=
  ∃ i j k m x y w, Archive M i t ∧ Archive M j l ∧ Archive M k f ∧ Archive M m n ∧
    Tag M i j x ∧ Tag M k m y ∧ Tag M x y w ∧ Tag M d w u

theorem treeParameterExists (h : SyntaxTree M d t l f n) :
    ∃ u, Ordinals M u ∧ TreeParameter M u d t l f n := by
  obtain ⟨o,_,p,_,_,sub,nb,g,leaf,_⟩ := h
  have e (s) (hs : M.mem s t) := wordExpress o (p _ hs)
  obtain ⟨_,i⟩ := archiveExists e
  obtain ⟨_,j⟩ := archiveExists (a:=l) (fun _ hs => e _ (sub _ hs))
  obtain ⟨_,m⟩ := archiveExists (a:=n) (fun _ hs => e _ (nb _ hs))
  obtain ⟨_,k⟩ := archiveExists (a:=f) (by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := g.1 _ hx
    exact (e _ (sub _ hs)).ordered (wordExpress (omegaOrdinal M) (leaf _ hs).1))
  obtain ⟨_,x⟩ := tagExists i.1 j.1
  obtain ⟨_,y⟩ := tagExists k.1 m.1
  obtain ⟨_,w⟩ := tagExists x.ord y.ord
  obtain ⟨_,u⟩ := tagExists (u:=d) (fun _ hi => memberOrd o hi) w.ord
  exact ⟨_,u.ord,_,_,_,_,_,_,_,i,j,k,m,x,y,w,u⟩

theorem TreeParameter.unique {d' t' l' f' n' : M.obj} (o : M.Ordinal d) (o' : M.Ordinal d')
    (h : TreeParameter M u d t l f n) (g : TreeParameter M u d' t' l' f' n') :
    d = d' ∧ t = t' ∧ l = l' ∧ f = f' ∧ n = n' := by
  obtain ⟨_,_,_,_,_,_,_,i,j,k,m,x,y,w,p⟩ := h
  obtain ⟨_,_,_,_,_,_,_,i',j',k',m',x',y',w',p'⟩ := g
  obtain ⟨rfl,rfl⟩ := p.inj p' (fun _ hi => memberOrd o hi) w.ord
    (fun _ hi => memberOrd o' hi) w'.ord
  obtain ⟨rfl,rfl⟩ := w.inj w' x.ord y.ord x'.ord y'.ord
  obtain ⟨rfl,rfl⟩ := x.inj x' i.1 j.1 i'.1 j'.1
  obtain ⟨rfl,rfl⟩ := y.inj y' k.1 m.1 k'.1 m'.1
  exact ⟨rfl,i.unique i',j.unique j',k.unique k',m.unique m'⟩

def Accepts (M : Sets.{u}) (u x : M.obj) :=
  ∃ d t l f n v, M.Ordinal d ∧ TreeParameter M u d t l f n ∧
    Evaluation M d t l f n x v ∧ M.mem M.empty v

theorem CodeFor.decoded (h : CodeFor M a d t l f n) (k : TreeParameter M u d t l f n)
    (hx : Baire M x) : Accepts M u x ↔ M.mem x a := by
  obtain ⟨v,hv,e⟩ := h.2 x hx
  constructor
  · rintro ⟨_,_,_,_,_,_,o,g,w,l⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k.unique h.1.1 o g
    obtain rfl := evaluationUnique h.1 hv w
    exact e.mp l
  exact fun l => ⟨_,_,_,_,_,_,h.1.1,k,hv,e.mpr l⟩

theorem borelOrdinalSet (ad : ADPlus M) (h : ∀ x, M.mem x a → Baire M x) :
    ∃ u, Ordinals M u ∧ ∀ x, Baire M x → (Accepts M u x ↔ M.mem x a) := by
  obtain ⟨_,_,_,_,_,t,k⟩ := ad.borel a h
  obtain ⟨_,o,q⟩ := treeParameterExists t
  exact ⟨_,o,fun _ hx => CodeFor.decoded ⟨t,k⟩ q hx⟩

end IU611.L
