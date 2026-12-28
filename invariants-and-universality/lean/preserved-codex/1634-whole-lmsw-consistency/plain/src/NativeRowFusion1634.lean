import NativeTiers1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}


theorem fold {f : V.obj → V.obj} (j : InternalFn V f) (ik : V.InfiniteCard k)
    (l : V.AtMost A k) (h : ∀ x, V.mem x A → V.AtMost (f x) k) :
    ∃ S, V.AtMost S k ∧ ∀ y, V.mem y S ↔ ∃ x, V.mem x A ∧ V.mem y (f x) := by
  obtain ⟨Y,m⟩ := IU16410.Construct.replace (A:=A) (fun x y => f x = y)
    (DP.eq (j (DF.here _).up) (DF.here _)) (fun _ _ => ⟨_,rfl,fun _ e => e.symm⟩)
  obtain ⟨Z,z,n⟩ := image_sub j A Y (fun _ e => (m _).mpr ⟨_,e,rfl⟩)
  refine ⟨V.sUnion Z,count_union_bound ik (IU16410.ZFCModel.trans n l) ?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (z _).mp hy
    exact h _ hx
  · intro y
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨t,ht,b⟩
      obtain ⟨_,h',rfl⟩ := (z _).mp ht
      exact ⟨_,h',b⟩
    · exact fun ⟨_,u,v⟩ => ⟨_,(z _).mpr ⟨_,u,rfl⟩,v⟩

structure Run (V : ZFCModel.{0}) (T B K A : V.obj) (f : V.obj → V.obj) : Prop where
  valid : ∀ x, V.mem x A → (rows V T B K).valid (f x)
  line : ∀ x y, V.mem x A → V.mem y A → Comparable (rows V T B K) (f x) (f y)

theorem Run.both {f : V.obj → V.obj} (h : Run V T B K A f)
    {x y : V.obj} (u : V.mem x A) (v : V.mem y A) :
    ∃ z, V.mem z A ∧ Refines (rows V T B K) (f z) (f x) ∧ Refines (rows V T B K) (f z) (f y) := by
  rcases h.line _ _ u v with j|j
  · exact ⟨x,u,self (h.valid _ u),j⟩
  · exact ⟨y,v,j,self (h.valid _ v)⟩

theorem row_fusion (ik : V.InfiniteCard k) (n : V.Next k K) (sz : V.AtMost A k)
    {f : V.obj → V.obj} (j : InternalFn V f) (s : Run V T B K A f) :
    ∃ d r, Data V T B k d r ∧
      (∀ y, V.mem y r ↔ ∃ x, V.mem x A ∧ V.mem y (π₁ V (f x))) ∧
      ∀ x, V.mem x A → Refines (rows V T B K) (V.ordered d r) (f x) := by
  have entry (x) (hx : V.mem x A) := row_data ik n (s.valid _ hx)
  obtain ⟨D,ds,dm⟩ := fold (f:=fun t => π₀ V (f t)) (fun e => fieldDF V false (j e))
    ik sz (fun _ l => (entry _ l).dom)
  obtain ⟨R,rs,rm⟩ := fold (f:=fun t => π₁ V (f t)) (fun e => fieldDF V true (j e))
    ik sz (fun _ l => (entry _ l).size)
  have ok : Data V T B k D R := by
    refine ⟨?_,ds,?_,rs⟩
    · intro i hi
      obtain ⟨_,u,v⟩ := (dm _).mp hi
      exact (entry _ u).sub _ v
    · intro t ht
      obtain ⟨_,u,v⟩ := (rm _).mp ht
      obtain ⟨_,_,i,b,e⟩ := (entry _ u).edge _ v
      exact ⟨_,_,(dm _).mpr ⟨_,u,i⟩,b,e⟩
  refine ⟨D,R,ok,rm,?_⟩
  intro x hx
  have sub : V.sub (π₁ V (f x)) R := fun _ g => (rm _).mpr ⟨_,hx,g⟩
  refine ⟨valid_row ik n ok,s.valid _ hx,_,_,_,_,rfl,row_eq (s.valid _ hx),
    fun _ g => (dm _).mpr ⟨_,hx,g⟩,sub,?_⟩
  intro a b ha hb ne y hy
  refine ⟨?_,fun ⟨i,l⟩ => ⟨sub _ i,sub _ l⟩⟩
  rintro ⟨t,w⟩
  obtain ⟨i,hi,a₁⟩ := (rm _).mp t
  obtain ⟨l,hl,b₁⟩ := (rm _).mp w
  obtain ⟨m,hm,mi,ml⟩ := s.both hi hl
  obtain ⟨z,_,zx,zm⟩ := s.both hx hm
  exact ((row_le zx).2.2 _ _ ha hb ne _ hy).mp
    ⟨(row_le (zm.trans mi)).2.1 _ a₁,(row_le (zm.trans ml)).2.1 _ b₁⟩

end Lock
end
end IU1634.Native
