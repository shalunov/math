import IU611Trace

/-! The tree cut out by parameter traces is itself a real image, and
new choices can be appended to an existing trace. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}
variable {l n u m r : M.obj}

def Retained (M : Sets.{u}) (d t n h c u : M.obj) := ∀ s, M.mem s u ↔
  M.mem s t ∧ ∃ y, M.Map y M.omega c ∧ Trace M d t n h y s

theorem retainedExists (d t n h c : M.obj) : ∃ u, Retained M d t n h c u :=
  separate t (P:=fun s => ∃ y, M.Map y M.omega c ∧ Trace M d t n h y s)
    (by repeat' first | apply D.trace | foStep)

theorem traceExtend (hh : M.Map h c (M.power t)) (hx : M.mem x c) (hv : M.atPair h x v)
    (hy : M.Map y M.omega c) (tr : Trace M d t n h y s) (hi : M.mem i M.omega)
    (hs : M.Map s i d) (e : Child M d s w) (pick : Pick M d t n v s i w) :
    ∃ g, M.Map g M.omega c ∧ Trace M d t n h g w := by
  obtain ⟨g,hg,gi,prev⟩ := updateStream hy hx hi
  have mw := childLength e hs
  refine ⟨g,hg,?_⟩
  intro j p q mp qt pq qw x' v' ex ev
  have mq := childLength pq mp
  have ji := subDom mq mw qw _ (succMem.mpr (.inr rfl))
  rw [(val (graph hg) ex).2] at ev
  rcases succMem.mp ji with lt|rfl
  · have sub := prefixIn mq hs mw qw e.1 (succBelow (natOrdinal hi) lt)
    rw [prev _ lt] at ev
    exact tr j p q mp qt pq sub _ _ (hy.2 _ (omegaTrans M _ hi _ lt)).2 ev
  obtain rfl := subExtMap mp hs mw (subsetTrans pq.1 qw) e.1
  obtain rfl := subExtMap mq mw mw qw (subRefl _)
  rw [gi] at ev
  rw [(val (graph hh) ev).2,←(val (graph hh) hv).2]
  exact pick

theorem partialRange {R : M.obj → M.obj → Prop} (dr : DefRel M R) (sm : RealImage M c b)
    (onto : ∀ y, M.mem y a → ∃ x, M.mem x b ∧ R x y)
    (un : ∀ x, M.mem x b → ∀ y v, M.mem y a → M.mem v a → R x y → R x v → y = v) :
    RealImage M c a := by
  obtain ⟨d,hd⟩ := separate b (P:=fun x => ∃ y, M.mem y a ∧ R x y)
    (by repeat' first | apply two dr | foStep)
  have sub : M.sub d b := fun _ h => ((hd _).mp h).1
  obtain ⟨f,hf,k⟩ := makeGraph dr (fun _ h => ((hd _).mp h).2)
    (fun _ h => un _ (sub _ h))
  obtain ⟨e,g,le,hg,o⟩ := sm.sub sub
  obtain ⟨p,hp,eq⟩ := compose hg hf
  refine ⟨_,_,le,hp,fun y hy => ?_⟩
  obtain ⟨x,hx,h⟩ := onto y hy
  have dx := (hd _).mpr ⟨hx,_,hy,h⟩
  obtain ⟨i,hi,rfl⟩ := o x dx
  exact ⟨_,hi,(eq i hi).trans (un _ hx _ _ (hf.2 _ dx).1 hy (k _ dx) h)⟩

theorem Retained.real (hu : Retained M d t n h c u) (hc : Cantor M c)
    (tree : SyntaxTree M d t l f n) (hh : M.Map h c (M.power t)) : RealImage M c u := by
  obtain ⟨b,hb⟩ := powerMaps M.omega c
  obtain ⟨p,hp⟩ := productExists M.omega b
  have sm := smallProduct (omegaSmall M) (sequencesSmall hc (fun _ k => (hb _).mp k)) hp
  let R := fun x s => ∃ i y, M.mem i M.omega ∧ M.Map y M.omega c ∧
    x = M.ordered i y ∧ M.Map s i d ∧ Trace M d t n h y s
  have dr : DefRel M R := by
    apply D.binary;unfold R;repeat' first | apply D.trace | foStep
  apply partialRange dr (sm.real hc)
  · intro s hs
    obtain ⟨ht,y,hy,e⟩ := (hu _).mp hs
    obtain ⟨i,hi,k⟩ := tree.2.2.1 _ ht
    exact ⟨_,(hp _).mpr ⟨_,_,hi,(hb _).mpr hy,rfl⟩,_,_,hi,hy,rfl,k,e⟩
  rintro x _ s w hs hw ⟨i,y,hi,hy,rfl,m,e⟩ ⟨j,v,_,_,eq,k,l⟩
  obtain ⟨rfl,rfl⟩ := orderedEq.mp eq
  exact Trace.unique tree hh hy ((hu _).mp hs).1 ((hu _).mp hw).1 m k hi e l

theorem Retained.next (hu : Retained M d t n h c u) (tree : SyntaxTree M d t l f n)
    (hh : M.Map h c (M.power t)) (hs : M.mem s u) (hx : M.mem x c) (hv : M.atPair h x v)
    (hw : M.mem w t) (e : Child M d s w) (p : M.mem s n ∨ M.mem w v) :
    ∃ q, M.mem q u ∧ Child M d s q ∧ (M.mem s n ∨ M.mem q v) := by
  obtain ⟨st,y,hy,tr⟩ := (hu _).mp hs
  obtain ⟨i,hi,m⟩ := tree.2.2.1 _ st
  obtain ⟨q,hq,l,k⟩ := pickExists tree.1 m hw e p
  exact ⟨_,(hu _).mpr ⟨hq,traceExtend hh hx hv hy tr hi m l k⟩,l,k.1⟩

end IU611.L
