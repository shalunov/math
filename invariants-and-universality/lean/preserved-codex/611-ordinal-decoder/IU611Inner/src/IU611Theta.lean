import IU611Shared

/-! A surjection C → λ is exactly the collapse map of the pulled-back
strict prewellorder. Only its comparison relation needs to descend
initially. In particular the two Θ's agree. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M N : Sets.{u}} [zm : ZF M] [zn : ZF N]
variable (j : Inclusion N M)
variable {a b c d r f i x y t s : N.obj}

variable {j}

theorem ontoDown (h : N.Map f a b) (k : M.Onto (j.up f) (j.up a) (j.up b)) :
    N.Onto f a b := by
  intro y hy
  obtain ⟨u,hu,e⟩ := k _ (j.mem.mpr hy)
  obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp hu
  rw [j.evaluate (graph h) hx] at e
  exact ⟨_,hx,j.injective e⟩

theorem ontoUp (h : N.Map f a b) (k : N.Onto f a b) :
    M.Onto (j.up f) (j.up a) (j.up b) := by
  intro y hy
  obtain ⟨t,ht,rfl⟩ := (j.members _ _).mp hy
  obtain ⟨x,hx,rfl⟩ := k _ ht
  exact ⟨_,j.mem.mpr hx,j.evaluate (graph h) hx⟩

theorem Shared.surjection (h : Shared j c) (hd : N.Ordinal d) {F : M.obj}
    (hf : M.Map F (j.up c) (j.up d)) (o : M.Onto F (j.up c) (j.up d)) :
    ∃ f, N.Map f c d ∧ N.Onto f c d ∧ j.up f = F := by
  let R := fun x y => ∃ i k, M.atPair F x i ∧ M.atPair F y k ∧ M.mem i k
  have dr : DefRel M R := by apply D.binary;unfold R;fo
  obtain ⟨r,sq,eq⟩ := binarySet (j.up c) dr
  obtain ⟨u,rfl⟩ := h.relation (realSelf c) (realSelf c) sq
  have coll : Fold M (j.up c) (j.up u) F := by
    refine ⟨graph hf,fun x hx y => ?_⟩
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := o _ ((j.ordinal hd).1 _ (hf.2 _ hx).1 _ hy)
      exact ⟨_,hi,(eq _ _ hi hx).mpr ⟨_,_,(hf.2 _ hi).2,(hf.2 _ hx).2,hy⟩,(hf.2 _ hi).2⟩
    rintro ⟨i,hi,e,k⟩
    obtain ⟨p,q,l,m,lt⟩ := (eq _ _ hi hx).mp e
    rw [(val (graph hf) l).2,(val (graph hf) m).2] at lt
    rw [(val (graph hf) k).2];exact lt
  obtain ⟨f,_,rfl⟩ := foldDown j coll
  exact ⟨_,j.mapDown hf,ontoDown (j.mapDown hf) o,rfl⟩

theorem Shared.theta (h : Shared j c) {θ : M.obj} (k : IsTheta M (j.up c) θ) :
    ∃ t, IsTheta N c t ∧ j.up t = θ := by
  obtain ⟨t,ht,rfl⟩ := h.ordinals _ k.1
  refine ⟨t,⟨ht,fun e => k.2.1 ((congrArg j.up e).trans j.empty),?_,?_⟩,rfl⟩
  · rintro ⟨f,hf,o⟩
    exact k.2.2.1 ⟨_,j.mapUp hf,ontoUp hf o⟩
  intro d hd ne
  obtain ⟨_,hf,o⟩ := k.2.2.2 _ (j.mem.mpr hd) (fun e => ne (j.injective (e.trans j.empty.symm)))
  obtain ⟨_,hf',o',_⟩ := h.surjection (memberOrd ht hd) hf o
  exact ⟨_,hf',o'⟩

theorem belowImage (h : IsTheta N c t) (hd : N.mem d t) : RealImage N c d := by
  by_cases ne : d = N.empty
  · have sub : N.sub d c := fun _ k => (zn.empty_spec _ (ne ▸ k)).elim
    exact (realSelf c).sub sub
  obtain ⟨_,hf,o⟩ := h.2.2.2 _ hd ne
  exact ⟨_,_,subsetInj (subRefl _),hf,o⟩

end IU611.L
