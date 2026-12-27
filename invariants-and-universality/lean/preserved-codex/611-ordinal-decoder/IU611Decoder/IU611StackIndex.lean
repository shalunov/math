import IU611CanonicalOrder

/-! Reindexing the entire internal stack, including nonstandard indices.
Lift fixes the bound variable and moves all free variables under a binder. -/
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

def Pull (M : Sets.{u}) (g s t : M.obj) :=
  ∀ i, M.mem i M.omega → M.app s i = M.app t (M.app g i)

def Lift (M : Sets.{u}) (g l : M.obj) :=
  M.app l M.empty = M.empty ∧ ∀ i, M.mem i M.omega →
    M.app l (M.succ i) = M.succ (M.app g i)

theorem indexMap {R : M.obj → M.obj → Prop} (defn : DefRel M R)
    (ex : ∀ i, M.mem i M.omega → ∃ j, M.mem j M.omega ∧ R i j)
    (un : ∀ i, M.mem i M.omega → ∀ j k, R i j → R i k → j = k) :
    ∃ g, M.Map g M.omega M.omega ∧ ∀ i, M.mem i M.omega → R i (M.app g i) :=
  makeGraph defn ex (fun i hi j k _ _ => un i hi j k)

theorem liftExists (mg : M.Map g M.omega M.omega) :
    ∃ l, M.Map l M.omega M.omega ∧ Lift M g l := by
  let R := fun i j => (i = M.empty ∧ j = M.empty) ∨
    ∃ k v, M.mem k M.omega ∧ i = M.succ k ∧ M.atPair g k v ∧ j = M.succ v
  have d : DefRel M R := by apply D.binary;unfold R;fo
  have ex (i) (hi : M.mem i M.omega) : ∃ j, M.mem j M.omega ∧ R i j := by
    rcases pred hi with rfl|⟨_,k,rfl⟩
    · exact ⟨_,z.infinity.1.1,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,z.infinity.1.2 _ (mg.2 _ k).1,.inr ⟨_,_,k,rfl,(mg.2 _ k).2,rfl⟩⟩
  have un (i) (_ : M.mem i M.omega) (j k) (h : R i j) (u : R i k) : j = k := by
    rcases h with ⟨rfl,rfl⟩|⟨_,_,l,rfl,v,rfl⟩ <;>
      rcases u with ⟨e,rfl⟩|⟨_,_,m,e,w,rfl⟩
    · rfl
    · exact (nonzero _ e.symm).elim
    · exact (nonzero _ e).elim
    obtain rfl := succEq l m e
    exact congrArg M.succ ((val (graph mg) v).2.trans (val (graph mg) w).2.symm)
  obtain ⟨l,ml,r⟩ := indexMap d ex un
  refine ⟨_,ml,un _ z.infinity.1.1 _ _ (r _ z.infinity.1.1) (.inl ⟨rfl,rfl⟩),fun i hi => ?_⟩
  exact un _ (z.infinity.1.2 i hi) _ _ (r _ (z.infinity.1.2 i hi))
    (.inr ⟨_,_,hi,rfl,(mg.2 _ hi).2,rfl⟩)

theorem Pushes.zero (h : Pushes M x s t) (mt : M.Map t M.omega a) :
    M.app t M.empty = x := (val (graph mt) h.1).2.symm

theorem Pushes.next (h : Pushes M x s t) (ms : M.Map s M.omega a)
    (mt : M.Map t M.omega a) (hi : M.mem i M.omega) : M.app t (M.succ i) = M.app s i :=
  (val (graph mt) (h.2 _ hi _ rfl _ (ms.2 _ hi).2)).2.symm

theorem Pull.lift (h : Pull M g s t) (mg : M.Map g M.omega M.omega)
    (hl : Lift M g l) (ms : M.Map s M.omega a) (mt : M.Map t M.omega a)
    (mv : M.Map v M.omega a) (mw : M.Map w M.omega a)
    (p : Pushes M x s v) (q : Pushes M x t w) : Pull M l v w := by
  intro i hi
  rcases pred hi with rfl|⟨i,k,rfl⟩
  · rw [hl.1,p.zero mv,q.zero mw]
  rw [hl.2 _ k,p.next ms mv k,q.next mt mw (mg.2 _ k).1,h i k]

theorem D.pull {g s t : α → M.obj} (hg : E.V g) (hs : E.V s) (ht : E.V t) :
    D E (fun x => ∀ i j y, M.atPair (g x) i j → M.atPair (s x) i y → M.atPair (t x) j y) := by fo

def Matching (M : Sets.{u}) (g s t : M.obj) :=
  ∀ i j y, M.atPair g i j → M.atPair s i y → M.atPair t j y

theorem pull_iff (mg : M.Map g M.omega M.omega)
    (ms : M.Map s M.omega a) (mt : M.Map t M.omega a) : Pull M g s t ↔ Matching M g s t := by
  constructor
  · intro h i j y l k
    obtain ⟨hi,rfl⟩ := val (graph mg) l
    rw [(val (graph ms) k).2,h _ hi]
    exact (mt.2 _ (mg.2 _ hi).1).2
  intro h i hi
  exact (val (graph mt) (h _ _ _ (mg.2 _ hi).2 (ms.2 _ hi).2)).2

end IU611.L
