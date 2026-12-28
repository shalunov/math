import NativeM31634

/-! Two equivalent descriptions of a locked tier. The whole relation
has small support exactly when all active fibres do. -/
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
variable {V : ZFCModel.{0}} {T B k K d r i p q t : V.obj}

def Edges (V : ZFCModel.{0}) (d B r : V.obj) :=
  ∀ t, V.mem t r → ∃ i j, V.mem i d ∧ V.mem j B ∧ t = V.ordered i j

structure Data (V : ZFCModel.{0}) (T B k d r : V.obj) : Prop where
  sub : V.sub d T
  dom : V.AtMost d k
  edge : Edges V d B r
  size : V.AtMost r k

theorem fibre_size {S : V.obj} (b : V.AtMost r k)
    (s : ∀ y, V.mem y S → V.atPair r i y) : V.AtMost S k := by
  obtain ⟨R,u⟩ := V.defineRel S r (fun y t => t = V.ordered i y) (by slots1634)
  exact IU16410.ZFCModel.trans (disjoint_codes u (fun _ h => ⟨_,s _ h,rfl⟩)
    (fun _ _ _ _ _ _ e f => (ordered_inj (M:=V) (e.symm.trans f)).2)) b

theorem data_iff (ik : V.InfiniteCard k) (n : V.Next k K) :
    Tier V T B K d r ↔ Data V T B k d r := by
  constructor
  · rintro ⟨s,⟨a,h,b⟩,e,f⟩
    have size := IU16410.ZFCModel.trans b (next_low n h)
    refine ⟨s,size,e,?_⟩
    obtain ⟨R,t⟩ := V.defineRel d r (fun i x => ∃ y, x = V.ordered i y) (by slots1634)
    apply cover_bound (r:=R) ik size
    · intro x hx
      obtain ⟨i,j,hi,_,u⟩ := e _ hx
      exact ⟨_,hi,(t.2 _ _ hi hx).mpr ⟨_,u⟩⟩
    intro i hi C u
    obtain ⟨A,_,⟨l,hl,v⟩,m⟩ := f i hi
    obtain ⟨F,j⟩ := V.defineRel C A (fun x y => x = V.ordered i y) (by slots1634)
    apply IU16410.ZFCModel.trans _ (IU16410.ZFCModel.trans v (next_low n hl))
    apply disjoint_codes j
    · intro x hx
      obtain ⟨p,q⟩ := (u _).mp hx
      obtain ⟨y,rfl⟩ := (t.2 _ _ hi p).mp q
      obtain ⟨_,_,_,hy,z⟩ := e _ p
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) z
      exact ⟨_,(m _ hy).mpr p,rfl⟩
    · exact fun _ _ _ _ _ _ x y => x.trans y.symm
  · intro u
    refine ⟨u.sub,⟨_,n.2.1,u.dom⟩,u.edge,?_⟩
    intro j _
    obtain ⟨A,a⟩ := V.defineSet B (fun y => V.atPair r j y) (by slots1634)
    exact ⟨A,fun _ h => ((a _).mp h).1,⟨_,n.2.1,fibre_size (i:=j) u.size
      (fun _ h => ((a _).mp h).2)⟩,fun _ h => (a _).trans (and_iff_right h)⟩

theorem Data.join {e s : V.obj} (ik : V.InfiniteCard k)
    (a : Data V T B k d r) (b : Data V T B k e s) :
    Data V T B k (join V d e) (join V r s) := by
  refine ⟨fun _ h => ((join_iff _ _ _ _).mp h).elim (a.sub _) (b.sub _),
    join_bound ik a.dom b.dom,?_,join_bound ik a.size b.size⟩
  intro x hx
  rcases (join_iff _ _ _ _).mp hx with g|g
  · obtain ⟨_,_,u,v,e⟩ := a.edge _ g
    exact ⟨_,_,(join_iff _ _ _ _).mpr (.inl u),v,e⟩
  obtain ⟨_,_,u,v,e⟩ := b.edge _ g
  exact ⟨_,_,(join_iff _ _ _ _).mpr (.inr u),v,e⟩

theorem Data.keys {x y : V.obj} (a : Data V T B k d r) (h : V.atPair r x y) :
    V.mem x d ∧ V.mem y B := by
  obtain ⟨_,_,u,v,e⟩ := a.edge _ h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  exact ⟨u,v⟩

theorem row_eq (a : (rows V T B K).valid p) : p = V.ordered (π₀ V p) (π₁ V p) := by
  obtain ⟨d,r,rfl,_⟩ := a
  rw [π₀_pair,π₁_pair]

theorem row_data (ik : V.InfiniteCard k) (n : V.Next k K) (a : (rows V T B K).valid p) :
    Data V T B k (π₀ V p) (π₁ V p) := by
  obtain ⟨d,r,rfl,m⟩ := a
  rw [π₀_pair,π₁_pair]
  exact (data_iff ik n).mp m

theorem row_le (b : Refines (rows V T B K) p q) :
    preserve V B (π₀ V p) (π₁ V p) (π₀ V q) (π₁ V q) := by
  obtain ⟨_,_,d,r,e,s,rfl,rfl,u⟩ := b
  simpa only [π₀_pair,π₁_pair]

theorem valid_row (ik : V.InfiniteCard k) (n : V.Next k K) (a : Data V T B k d r) :
    (rows V T B K).valid (V.ordered d r) := ⟨_,_,rfl,(data_iff ik n).mpr a⟩
end Lock
end
end IU1634.Native
