import IU13BDyFiber

/-! Every directed internal family of nonempty subsets of Cantor space has a cluster point. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}

def Wide (M : ZFCModel.{u}) (F i x : M.obj) :=
  ∀ D, M.mem D F → ∃ y, M.mem y D ∧ same M i x y

def Right (M : ZFCModel.{u}) (F i x : M.obj) :=
  ∀ D, M.mem D F → ∃ y, M.mem y D ∧ same M i x y ∧ M.mem i y

theorem coordinates (F : M.obj) :
    ∃ x, real M x ∧ ∀ i, M.mem i M.omega → (M.mem i x ↔ Right M F i x) := by
  obtain ⟨P,p'⟩ := M.cartesian (M.power M.omega) (M.power M.omega)
  obtain ⟨Q,q'⟩ := M.cartesian P P
  obtain ⟨S,s⟩ := M.relate M.omega Q (M.env F)
    (fun t => ∃ a b c d p q, t 1 = M.ordered p q ∧ p = M.ordered a b ∧
      q = M.ordered c d ∧ Right M (t 2) (t 0) a) (by unfold Right same; int16410)
  change M.Rel M.omega Q S (fun i z => ∃ a b c d p q, z = M.ordered p q ∧
    p = M.ordered a b ∧ q = M.ordered c d ∧ Right M F i a) at s
  have o := real_omega M
  obtain ⟨x,hx,h⟩ := responseI S o o o
  refine ⟨x,hx,?_⟩
  intro i hi
  apply (h _ hi).trans
  have ch (a) (e : Wadge.part M i x a) : Right M F i a ↔ Right M F i x := by
    have m (j) (hj : M.mem j i) : M.mem j a ↔ M.mem j x :=
      (e j).trans ⟨And.right,fun y => ⟨hj,y⟩⟩
    exact ⟨fun w D n => by
      obtain ⟨y,hy,z,l⟩ := w D n
      exact ⟨y,hy,fun j hj => (m j hj).symm.trans (z j hj),l⟩,fun w D n => by
      obtain ⟨y,hy,z,l⟩ := w D n
      exact ⟨y,hy,fun j hj => (m j hj).trans (z j hj),l⟩⟩
  constructor
  · rintro ⟨a,b,c,d,_,_,_,t',_,_,_,rfl,rfl,rfl,k'⟩
    obtain ⟨_,_,_,r'',e⟩ := s.1 _ k'
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    obtain ⟨a',_,_,_,_,_,j',rfl,rfl,k'⟩ := (s.2 _ _ hi r'').mp k'
    obtain ⟨v',_⟩ := ordered_inj (M := M) j'
    obtain ⟨rfl,_⟩ := ordered_inj (M := M) v'
    exact (ch _ t').mp k'
  · intro a'
    obtain ⟨a,m,k⟩ := truncate hi x
    obtain ⟨b,n,l⟩ := truncate hi M.omega
    have e := (p' _).mpr ⟨_,_,m,n,rfl⟩
    have e' := (p' _).mpr ⟨_,_,n,n,rfl⟩
    exact ⟨a,b,b,b,_,_,_,k,l,l,l,rfl,rfl,rfl,
      (s.2 _ _ hi ((q' _).mpr ⟨_,_,e,e',rfl⟩)).mpr ⟨_,_,_,_,_,_,rfl,rfl,rfl,(ch _ k).mpr a'⟩⟩

def Directed (M : ZFCModel.{u}) (F : M.obj) :=
  (∀ D, M.mem D F → ∃ x, M.mem x D) ∧
    ∀ D E, M.mem D F → M.mem E F → ∃ C, M.mem C F ∧ M.sub C D ∧ M.sub C E

theorem cluster (d' : Directed M F) :
    ∃ x, real M x ∧ ∀ i, M.mem i M.omega → Wide M F i x := by
  obtain ⟨x,hx,h⟩ := coordinates (M := M) F
  refine ⟨x,hx,M.induct (push F (M.env x)) (fun t => Wide M (t 1) (t 0) (t 2))
    (by unfold Wide same; int16410) ?_ ?_⟩
  · intro D hd
    obtain ⟨y,m⟩ := d'.1 _ hd
    exact ⟨_,m,fun j hj => (M.laws.empty_spec j hj).elim⟩
  intro i hi ih
  change Wide M F i x at ih
  change Wide M F (M.succ i) x
  intro D hd
  by_cases n : M.mem i x
  · obtain ⟨y,m,s,t'⟩ := (h _ hi).mp n D hd
    exact ⟨y,m,s.next ⟨fun _ => t',fun _ => n⟩⟩
  apply Classical.byContradiction
  intro bad
  refine n ((h _ hi).mpr ?_)
  intro E he
  obtain ⟨C,z,u',v'⟩ := d'.2 D E hd he
  obtain ⟨y,m,s⟩ := ih C z
  refine ⟨y,v' _ m,s,Classical.byContradiction fun no => bad
    ⟨y,u' _ m,s.next ⟨fun k => (n k).elim,fun k => (no k).elim⟩⟩⟩

end IU13B.ModelBT.Line.Dyad
