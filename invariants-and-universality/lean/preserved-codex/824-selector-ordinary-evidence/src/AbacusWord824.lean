import Transfer824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824
universe u
variable {M : Sets.{u}}
namespace ZF
open Syntax

/-- Replacement for a formula on (value, spare, argument, parameters).
The spare slot holds the graph entry, and cannot affect the predicate. -/
theorem tabulate (h : ZF M) {D Y : M.obj} (P : M.obj → M.obj → Prop)
    (q : Formula) (s : Nat → M.obj)
    (present : ∀ x, M.mem x D → ∀ y t, q.holds M.mem (push y (push t (push x s))) ↔ P x y)
    (total : ∀ x, M.mem x D → ∃ y, M.mem y Y ∧ P x y ∧ ∀ z, P x z → z = y) :
    ∃ g, M.Map g D Y ∧ ∀ x, M.mem x D → P x (M.app g x) := by
  let f := someQ (both (ord 1 2 0) q)
  have spec : ∀ x, M.mem x D → ∀ t, f.holds M.mem (push t (push x s)) ↔
      ∃ y, t = M.ordered x y ∧ P x y := by
    intro x hx t
    unfold f
    rw [some_ok]
    apply exists_congr
    intro y
    rw [both_ok,ord_ok _ h,present x hx]
    rfl
  obtain ⟨g,hg⟩ := h.replacement f s D (by
    intro x hx
    obtain ⟨y,_,py,uy⟩ := total x hx
    refine ⟨_,(spec _ hx _).mpr ⟨y,rfl,py⟩,?_⟩
    intro t ht
    obtain ⟨z,rfl,pz⟩ := (spec _ hx _).mp ht
    rw [uy z pz])
  have eq : ∀ x, M.mem x D → M.mem (M.app g x) Y ∧ P x (M.app g x) ∧ M.atPair g x (M.app g x) := by
    intro x hx
    obtain ⟨y,hy,py,uy⟩ := total x hx
    have gy : M.atPair g x y := (hg _).mpr ⟨x,hx,(spec _ hx _).mpr ⟨y,rfl,py⟩⟩
    have a : M.app g x = y := by
      apply h.application _ _ _ gy
      intro z gz
      obtain ⟨u,hu,t⟩ := (hg _).mp gz
      obtain ⟨v,e,pv⟩ := (spec _ hu _).mp t
      obtain ⟨rfl,rfl⟩ := h.ordered_inj e
      exact uy _ pv
    rw [a]
    exact ⟨hy,py,gy⟩
  refine ⟨g,⟨?_,fun x hx => ⟨(eq x hx).1,(eq x hx).2.2⟩⟩,fun x hx => (eq x hx).2.1⟩
  intro t ht
  obtain ⟨x,hx,u⟩ := (hg _).mp ht
  obtain ⟨v,rfl,pv⟩ := (spec _ hx _).mp u
  obtain ⟨_,_,_,uniq⟩ := total x hx
  exact ⟨x,hx,by rw [uniq v pv,uniq _ (eq x hx).2.1]⟩

theorem cell_app (h : ZF M) {g X Y i : M.obj} (mg : M.Map g X Y) (hi : M.mem i X)
    (t : M.obj) : M.atPair g i t ↔ M.app g i = t :=
  ⟨fun u => (h.fmap mg u).2,fun e => e ▸ (mg.2 _ hi).2⟩

theorem zip (h : ZF M) {X a b : M.obj} (ma : M.Map a X M.omega) (mb : M.Map b X M.omega) :
    ∃ f, M.Map f X M.omega ∧ ∀ i, M.mem i X → idx M (M.app a i) (M.app b i) (M.app f i) := by
  let q := someQ (someQ (both (cell 5 4 1) (both (cell 6 4 0) (index 7 1 0 2))))
  refine h.tabulate (fun i t => idx M (M.app a i) (M.app b i) t)
    q (push a (push b fun _ => M.omega)) ?_ ?_
  · intro i hi t z
    unfold q
    rw [some_ok]
    have norm : ∀ x y, (both (cell 5 4 1) (both (cell 6 4 0) (index 7 1 0 2))).holds M.mem
        (push y (push x (push t (push z (push i (push a (push b fun _ => M.omega))))))) ↔
          M.app a i = x ∧ M.app b i = y ∧ idx M x y t := by
      intro x y
      rw [both_ok,cell_ok _ h,both_ok,cell_ok _ h,index_ok h _ _ _ _ _ rfl]
      simp only [push,h.cell_app ma hi,h.cell_app mb hi]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := (some_ok ..).mp hx
      obtain ⟨rfl,rfl,e⟩ := (norm x y).mp hy
      exact e
    · exact fun e => ⟨_,(some_ok ..).mpr ⟨_,(norm _ _).mpr ⟨rfl,rfl,e⟩⟩⟩
  · intro i hi
    obtain ⟨v,hv⟩ := Address.index_total h (ma.2 _ hi).1 (mb.2 _ hi).1
    exact ⟨v,hv.2.2.1,hv,fun _ e => Address.index_unique h e hv⟩

theorem unzip (h : ZF M) {X f : M.obj} (mf : M.Map f X M.omega) :
    ∃ a b, M.Map a X M.omega ∧ M.Map b X M.omega ∧
      ∀ i, M.mem i X → idx M (M.app a i) (M.app b i) (M.app f i) := by
  let s := push f fun _ => M.omega
  let L := fun i a => ∃ b, idx M a b (M.app f i)
  let R := fun i b => ∃ a, idx M a b (M.app f i)
  have l : ∃ a, M.Map a X M.omega ∧ ∀ i, M.mem i X → L i (M.app a i) := by
    refine h.tabulate L (someQ (someQ (both (cell 5 4 0) (index 6 2 1 0)))) s ?_ ?_
    · intro i hi a t
      rw [some_ok]
      apply exists_congr
      intro b
      rw [some_ok]
      have norm : ∀ v, (both (cell 5 4 0) (index 6 2 1 0)).holds M.mem
          (push v (push b (push a (push t (push i s))))) ↔ M.app f i = v ∧ idx M a b v := by
        intro v
        rw [both_ok,cell_ok _ h,index_ok h _ _ _ _ _ rfl]
        exact and_congr (h.cell_app mf hi _) Iff.rfl
      simp only [norm,exists_eq_left']
    · intro i hi
      obtain ⟨a,b,u⟩ := Address.address h _ (mf.2 _ hi).1
      refine ⟨a,u.1,⟨b,u⟩,?_⟩
      rintro x ⟨y,v⟩
      exact (Address.unique h v u).1
  have r : ∃ b, M.Map b X M.omega ∧ ∀ i, M.mem i X → R i (M.app b i) := by
    refine h.tabulate R (someQ (someQ (both (cell 5 4 0) (index 6 1 2 0)))) s ?_ ?_
    · intro i hi b t
      rw [some_ok]
      apply exists_congr
      intro a
      rw [some_ok]
      have norm : ∀ v, (both (cell 5 4 0) (index 6 1 2 0)).holds M.mem
          (push v (push a (push b (push t (push i s))))) ↔ M.app f i = v ∧ idx M a b v := by
        intro v
        rw [both_ok,cell_ok _ h,index_ok h _ _ _ _ _ rfl]
        exact and_congr (h.cell_app mf hi _) Iff.rfl
      simp only [norm,exists_eq_left']
    · intro i hi
      obtain ⟨a,b,u⟩ := Address.address h _ (mf.2 _ hi).1
      refine ⟨b,u.2.1,⟨a,u⟩,?_⟩
      rintro y ⟨x,v⟩
      exact (Address.unique h v u).2
  obtain ⟨a,ma,ha⟩ := l
  obtain ⟨b,mb,hb⟩ := r
  refine ⟨a,b,ma,mb,?_⟩
  intro i hi
  obtain ⟨x,u⟩ := ha i hi
  obtain ⟨y,v⟩ := hb i hi
  rw [← (Address.unique h u v).2]
  exact u
end ZF
end Brief824
