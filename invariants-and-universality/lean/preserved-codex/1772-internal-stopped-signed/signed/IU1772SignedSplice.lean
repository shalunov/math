import IU1772SignedJoin
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! Readouts and genericity for a tagged ground splice. -/
variable {S : ZFSet.{u}}

theorem old_in (i : ZFSet.{u}) : S ⊆ insert i S := fun _ h => mem_insert_of_mem _ h

theorem oldTag (hx : x ∈ U) : pair D x ∈ taggedPool D i U C :=
  mem_union.mpr (.inl (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,hx⟩))

theorem newTag (hx : x ∈ C) : pair i x ∈ taggedPool D i U C :=
  mem_union.mpr (.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,hx⟩))

variable (b0 : Bank M D U A R) (hs : S ∈ M) (sub : S ⊆ D) (hi : i ∈ D)
  (out : i ∉ S) (P : InternalForcing M)
local notation "B₁" => joined b0 hs sub hi out P
local notation "P₁" => Bank.site (joined b0 hs sub hi out P) (mem_insert i S)

theorem old_carrier (hj : j ∈ S) :
    x ∈ ((B₁).site (old_in i hj)).carrier ↔ ∃ a ∈ (b0.site (sub hj)).carrier, x = pair D a := by
  constructor
  · intro h
    obtain ⟨a,ha,e,k⟩ := (tag_old out hj).mp (rel_pair.mp (fiber_iff.mp h).2).2.2
    exact ⟨a,fiber_iff.mpr ⟨ha,k⟩,e⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨m,k⟩ := fiber_iff.mp ha
    exact fiber_iff.mpr ⟨oldTag m,rel_pair.mpr ⟨old_in i hj,oldTag m,
      (tag_old out hj).mpr ⟨a,m,rfl,k⟩⟩⟩

theorem old_order (hj : j ∈ S) (hx : x ∈ (b0.site (sub hj)).carrier)
    (hy : y ∈ (b0.site (sub hj)).carrier) :
    pair (pair D x) (pair D y) ∈ ((B₁).site (old_in i hj)).orderCode ↔
      pair x y ∈ (b0.site (sub hj)).orderCode := by
  have l := (old_carrier b0 hs sub hi out P hj).mpr ⟨_,hx,rfl⟩
  have r := (old_carrier b0 hs sub hi out P hj).mpr ⟨_,hy,rfl⟩
  have k := tagged_iff (R := R) (O := P.orderCode) b0.space b0.dom
    (b0.space.down b0.dom hi) b0.res P.carrier_mem (old_in i hj) (fiber_iff.mp l).1 (fiber_iff.mp r).1
  have e := cmp_iff (φ := fun _ a _ b => (j = i → pair a b ∈ P.orderCode) ∧ (j ≠ i → AtLe R j a b))
    b0.dom (b0.space.down b0.res (fiber_iff.mp hx).1) b0.dom (b0.space.down b0.res (fiber_iff.mp hy).1)
  have ne : j ≠ i := by rintro rfl; exact out hj
  exact rel_pair.trans ((and_iff_right l).trans ((and_iff_right r).trans (k.trans (e.trans
    ((show ((j = i → pair x y ∈ P.orderCode) ∧ (j ≠ i → AtLe R j x y)) ↔ AtLe R j x y
      from ⟨fun h => h.2 ne,fun h => ⟨fun t => (ne t).elim,fun _ => h⟩⟩).trans
      (rel_pair.trans ((and_iff_right hx).trans (and_iff_right hy))).symm)))))

theorem new_carrier : x ∈ (P₁).carrier ↔ ∃ a ∈ P.carrier, x = pair i a := by
  constructor
  · intro h
    exact (tag_new out).mp (rel_pair.mp (fiber_iff.mp h).2).2.2
  · rintro ⟨a,ha,rfl⟩
    exact fiber_iff.mpr ⟨newTag ha,rel_pair.mpr ⟨mem_insert _ _,newTag ha,
      (tag_new out).mpr ⟨_,ha,rfl⟩⟩⟩

theorem new_order (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) :
    pair (pair i x) (pair i y) ∈ (P₁).orderCode ↔ pair x y ∈ P.orderCode := by
  have l := (new_carrier b0 hs sub hi out P).mpr ⟨_,hx,rfl⟩
  have r := (new_carrier b0 hs sub hi out P).mpr ⟨_,hy,rfl⟩
  have m := b0.space.down b0.dom hi
  have k := tagged_iff (R := R) (O := P.orderCode) b0.space b0.dom m b0.res P.carrier_mem
    (mem_insert i S) (fiber_iff.mp l).1 (fiber_iff.mp r).1
  have e := cmp_iff (φ := fun _ a _ b => (i = i → pair a b ∈ P.orderCode) ∧ (i ≠ i → AtLe R i a b))
    m (P.down P.carrier_mem hx) m (P.down P.carrier_mem hy)
  exact rel_pair.trans ((and_iff_right l).trans ((and_iff_right r).trans (k.trans (e.trans
    ⟨fun h => h.1 rfl,fun h => ⟨fun _ => h,fun t => (t rfl).elim⟩⟩))))

theorem splice_mem (hx : x ∈ U) (old : ∀ j ∈ S, pair j x ∈ A) (hy : y ∈ P.carrier) :
    prod S {pair D x} ∪ prod {i} {pair i y} ∈ (B₁).forcing.carrier := by
  have W := b0.space
  have m := singleton_mem W (W.down b0.dom hi)
  have h := ((B₁).narrow hs (old_in i)).constant (oldTag hx) (fun j hj =>
    rel_pair.mpr ⟨old_in i hj,oldTag hx,(tag_old out hj).mpr ⟨_,hx,rfl,old j hj⟩⟩)
  have k := ((B₁).narrow m (single_sub (mem_insert i S))).constant (newTag hy) (by
    intro j hj
    rw [mem_singleton.mp hj]
    exact rel_pair.mpr ⟨mem_insert _ _,newTag hy,(tag_new out).mpr ⟨_,hy,rfl⟩⟩)
  have e : insert i S \ S = ({i} : ZFSet.{u}) := by
    apply ZFSet.ext
    intro a
    rw [mem_sdiff,mem_insert_iff,mem_singleton]
    exact ⟨fun u => u.1.resolve_right u.2,by rintro rfl; exact ⟨.inl rfl,out⟩⟩
  refine graph_iff.mpr (glue W (old_in i) (graph_iff.mp h) ?_)
  rw [e]
  exact graph_iff.mp k

def decoded (G : Set (B₁).forcing.Conditions) : Set P.Conditions :=
  {p | ∃ q ∈ (B₁).read (mem_insert i S) '' G, q.val = pair i p.val}

theorem decoded_generic {G : Set (B₁).forcing.Conditions} (hG : Generic (B₁).forcing G) :
    Generic P (decoded b0 hs sub hi out P G) := by
  have g := (B₁).site_generic (mem_insert i S) hG
  have e {x} := new_carrier (x := x) b0 hs sub hi out P
  have l {x y} := new_order (x := x) (y := y) b0 hs sub hi out P
  constructor
  · obtain ⟨p,hp⟩ := g.nonempty
    obtain ⟨a,ha,k⟩ := e.mp p.property
    exact ⟨⟨a,ha⟩,p,hp,k⟩
  · rintro x y ⟨p,hp,k⟩ ⟨q,hq,m⟩
    obtain ⟨r,hr,rp,rq⟩ := g.directed hp hq
    obtain ⟨a,ha,u⟩ := e.mp r.property
    unfold InternalForcing.le at rp rq
    rw [u,k] at rp
    rw [u,m] at rq
    exact ⟨⟨a,ha⟩,⟨r,hr,u⟩,(l ha x.property).mp rp,(l ha y.property).mp rq⟩
  · rintro x y ⟨p,hp,k⟩ le
    refine ⟨⟨_,e.mpr ⟨_,y.property,rfl⟩⟩,g.upward hp ?_,rfl⟩
    unfold InternalForcing.le
    rw [k]
    exact (l x.property y.property).mpr le
  · intro Z hz zh dense
    have m := b0.space.prod (singleton_mem b0.space (b0.space.down b0.dom hi)) hz
    have lower : prod {i} Z ⊆ (P₁).carrier := by
      intro a h
      obtain ⟨j,hj,y,hy,rfl⟩ := mem_prod.mp h
      rw [mem_singleton.mp hj]
      exact e.mpr ⟨_,zh hy,rfl⟩
    have d (p : (P₁).Conditions) : ∃ q, (P₁).le q p ∧ q.val ∈ prod {i} Z := by
      obtain ⟨x,hx,k⟩ := e.mp p.property
      obtain ⟨y,b,z⟩ := dense ⟨_,hx⟩
      refine ⟨⟨_,e.mpr ⟨_,y.property,rfl⟩⟩,?_,pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,z⟩⟩
      unfold InternalForcing.le
      rw [k]
      exact (l y.property hx).mpr b
    obtain ⟨p,hp,k⟩ := g.meets m lower d
    obtain ⟨j,hj,y,hy,eq⟩ := mem_prod.mp k
    rw [mem_singleton.mp hj] at eq
    exact ⟨⟨_,zh hy⟩,⟨p,hp,eq⟩,hy⟩

end MixedBV.Ground.Relative.Native.Signed
end
