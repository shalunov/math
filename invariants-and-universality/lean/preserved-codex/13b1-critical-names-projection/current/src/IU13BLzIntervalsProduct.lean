import IU13BLzIntervalsPull

/-! Product maps preserve the actual open rectangles, hence pull back
Borel predicates in the internal square topologies. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {X Y t r P Q T R f A : M.obj}

def SquareInverse (M : ZFCModel.{u}) (X f A D : M.obj) : Prop :=
  ∀ x y, M.mem x X → M.mem y X →
    (M.atPair D x y ↔ M.atPair A (M.app f x) (M.app f y))

theorem pair_mem (hp : M.Product X X P) {x y : M.obj} (h : M.atPair P x y) :
    M.mem x X ∧ M.mem y X := by
  obtain ⟨u,v,a,b,k⟩ := (hp _).mp h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
  exact ⟨a,b⟩

theorem square_map (hp : M.Product X X P) (hq : M.Product Y Y Q) (hf : M.Map f X Y) :
    ∃ g, M.Map g P Q ∧ ∀ x y, M.mem x X → M.mem y X →
      M.app g (M.ordered x y) = M.ordered (M.app f x) (M.app f y) := by
  obtain ⟨S,s⟩ := M.relate P Q (M.env f) (fun a => ∃ x y u v, a 0 = M.ordered x y ∧
    a 1 = M.ordered u v ∧ M.atPair (a 2) x u ∧ M.atPair (a 2) y v) (by int16410)
  change M.Rel P Q S (fun z w => ∃ x y u v, z = M.ordered x y ∧
    w = M.ordered u v ∧ M.atPair f x u ∧ M.atPair f y v) at s
  obtain ⟨g,hg,r'⟩ := select s fun z hz => by
    obtain ⟨x,y,hx,hy,e⟩ := (hp _).mp hz
    exact ⟨_,(hq _).mpr ⟨_,_,(hf.2 _ hx).1,(hf.2 _ hy).1,rfl⟩,
      x,y,_,_,e,rfl,(hf.2 _ hx).2,(hf.2 _ hy).2⟩
  refine ⟨g,hg,fun x y hx hy => ?_⟩
  obtain ⟨u,v,_,_,e,n,a,b⟩ := r' _ ((hp _).mpr ⟨x,y,hx,hy,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  rw [n,map_at hf a,map_at hf b]

theorem continuous_square (hp : M.Product X X P) (hq : M.Product Y Y Q)
    (tp : ∀ U, M.mem U T ↔ OpenSquare M P t U) (tq : ∀ U, M.mem U R ↔ OpenSquare M Q r U)
    (hf : Cont M X t Y r f) :
    ∃ g, Cont M P T Q R g ∧ ∀ x y, M.mem x X → M.mem y X →
      M.app g (M.ordered x y) = M.ordered (M.app f x) (M.app f y) := by
  obtain ⟨g,hg,w⟩ := square_map hp hq hf.1
  refine ⟨g,⟨hg,?_⟩,w⟩
  intro V hv
  obtain ⟨D,d,p⟩ := inverse_set (M := M) g P V
  have l : Pre M P g V D := fun x =>
    ⟨fun m => ⟨d _ m,(inv_iff hg (d _ m)).mp ((p x (d _ m)).mp m)⟩,
      fun m => (p x m.1).mpr ((inv_iff hg m.1).mpr m.2)⟩
  refine ⟨D,(tp _).mpr ⟨d,?_⟩,l⟩
  intro x y z
  obtain ⟨i,k⟩ := (l _).mp z
  obtain ⟨hx,hy⟩ := pair_mem hp i
  rw [w _ _ hx hy] at k
  obtain ⟨U,W,u,a,b,c,r'⟩ := ((tq V).mp hv).2 _ _ k
  obtain ⟨E,e,m⟩ := hf.2 _ u
  obtain ⟨F,j,n⟩ := hf.2 _ a
  refine ⟨E,F,e,j,(m _).mpr ⟨hx,b⟩,(n _).mpr ⟨hy,c⟩,?_⟩
  intro v v' A' B'
  obtain ⟨i',j'⟩ := (m _).mp A'
  obtain ⟨p',q'⟩ := (n _).mp B'
  apply (l _).mpr
  exact ⟨(hp _).mpr ⟨_,_,i',p',rfl⟩,(w v v' i' p').symm ▸ (r' _ _ j' q')⟩

theorem square_pull (hp : M.Product X X P) (hq : M.Product Y Y Q)
    (hf : Cont M X t Y r f) (a : BorelSquare M Q r A) :
    ∃ D, BorelSquare M P t D ∧ SquareInverse M X f A D := by
  obtain ⟨T,B,tp,b,p⟩ := square_events M P t
  obtain ⟨R,C,tq,c,q⟩ := square_events M Q r
  obtain ⟨g,m,w⟩ := continuous_square hp hq tp tq hf
  obtain ⟨D,d,z⟩ := pull b c m ((q _).mpr a)
  refine ⟨D,(p _).mp d,fun x y hx hy => (z _).trans ?_⟩
  rw [w _ _ hx hy]
  exact ⟨And.right,fun h => ⟨(hp _).mpr ⟨_,_,hx,hy,rfl⟩,h⟩⟩

theorem square_ext {D : M.obj} (hp : M.Product X X P) (a : M.sub A P) (d : M.sub D P)
    (w : ∀ x y, M.mem x X → M.mem y X → (M.atPair A x y ↔ M.atPair D x y)) :
    A = D := by
  apply M.laws.ext
  intro z
  constructor
  · intro m
    obtain ⟨x,y,hx,hy,rfl⟩ := (hp _).mp (a z m)
    exact (w x y hx hy).mp m
  · intro m
    obtain ⟨x,y,hx,hy,rfl⟩ := (hp _).mp (d z m)
    exact (w x y hx hy).mpr m

end IU13B.ModelBT.Line.Intervals
