import IU1712Kinds
/-! Composition of represented maps and transfer of paths under an internal injection. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a b : ZFSet.{u}} {m : Arrow}

variable (U : Space N) (B : FiniteFrame N)
include U in
theorem composeMap (hX : X ∈ N) (hY : Y ∈ N) (hZ : Z ∈ N) (he : E ∈ N) (hf : F ∈ N)
    (e : MapTest m N omega X D Y H E) (f : MapTest m N omega Y H Z T F) :
    ∃ R ∈ N, MapTest m N omega X D Z T R := by
  obtain ⟨R,hr,r,c⟩ := composite U hX hY hZ he hf e.1 f.1
  refine ⟨R,hr,r,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,p⟩ := e.2.1 _ hi
    obtain ⟨k,hk,q⟩ := f.2.1 _ hj
    exact ⟨_,hk,(c _ _).mpr ⟨hi,hk,j,hj,p,q⟩⟩
  intro i hi k hk ik
  obtain ⟨_,_,j,hj,ij,jk⟩ := (c _ _).mp ik
  obtain ⟨b,a⟩ := e.2.2 i hi j hj ij
  obtain ⟨v,g⟩ := f.2.2 j hj k hk jk
  refine ⟨?_,?_⟩
  · have aux : Back N X D i Y H j → Back N Y H j Z T k → Back N X D i Z T k := by
      rintro ⟨A,ha,s,u⟩ ⟨C,hc,t,w⟩
      obtain ⟨M,hm,l,z⟩ := composite U hZ hY hX hc ha t s
      refine ⟨M,hm,l,?_⟩
      intro y hy ky
      obtain ⟨x,hx,jx,yx⟩ := w _ hy ky
      obtain ⟨o,ho,io,xo⟩ := u _ hx jx
      exact ⟨_,ho,io,(z _ _).mpr ⟨hy,ho,x,hx,yx,xo⟩⟩
    cases m with
    | ordinary => rfl
    | valency | forest => exact aux b v
  intro x hx y hy xy
  obtain ⟨_,_,z,hz,xz,zy⟩ := (c _ _).mp xy
  obtain ⟨p,q⟩ := a _ hx _ hz xz
  obtain ⟨s,t⟩ := g _ hz _ hy zy
  refine ⟨p.trans s,?_⟩
  cases m with
  | ordinary | valency => rfl
  | forest => exact fun n hn => (q n hn).trans (t n hn)

def PushEdges (X D E H : ZFSet.{u}) : Prop :=
  ∀ i j, pair i j ∈ H ↔ ∃ x ∈ X, ∃ y ∈ X, pair x i ∈ E ∧ pair y j ∈ E ∧ pair x y ∈ D

include U in
theorem pushExists (hX : X ∈ N) (hl : L ∈ N) (hd : D ∈ N) (he : E ∈ N)
    (d : Shape X D) (e : Injects X L E) :
    ∃ H ∈ N, Shape L H ∧ PushEdges X D E H := by
  have hv := (two he hd).cons hX
  let q := fun i j => ∃ x ∈ X, ∃ y ∈ X, pair x i ∈ E ∧ pair y j ∈ E ∧ pair x y ∈ D
  obtain ⟨H,hh,sub,r⟩ := cutPairs U hl hl hv (d := q)
    (Test.someIn U (parameter hv 0).up.up (Test.someIn U (parameter hv 0).up.up.up
      ((Test.edge U Slot.new.up Slot.new.up.up.up (parameter hv 1).up.up.up.up).and
        ((Test.edge U Slot.new Slot.new.up.up (parameter hv 1).up.up.up.up).and
          (Test.edge U Slot.new.up Slot.new (parameter hv 2).up.up.up.up)))))
  have p : PushEdges X D E H := by
    intro i j
    rw [r]
    refine ⟨fun h => h.2.2,fun h => ⟨?_,?_,h⟩⟩
    · obtain ⟨_,_,_,_,k,_⟩ := h
      exact (coords e.1 k).2
    · obtain ⟨_,_,_,_,_,k,_⟩ := h
      exact (coords e.1 k).2
  refine ⟨H,hh,⟨fun _ h => mem_prod.mp (sub h),?_⟩,p⟩
  intro i _ j _ ij
  obtain ⟨x,hx,y,hy,xi,yj,edge⟩ := (p i j).mp ij
  obtain ⟨ne,rev⟩ := d.2 x hx y hy edge
  exact ⟨fun eq => ne (e.2 _ _ _ (eq ▸ xi) yj),(p j i).mpr ⟨y,hy,x,hx,yj,xi,rev⟩⟩

theorem liftEdge (e : Injects X L E) (p : PushEdges X D E H)
    (xi : pair x a ∈ E) (yj : pair y b ∈ E) : pair x y ∈ D ↔ pair a b ∈ H := by
  refine ⟨fun h => (p _ _).mpr ⟨_,(coords e.1 xi).1,_,(coords e.1 yj).1,xi,yj,h⟩,?_⟩
  intro h
  obtain ⟨s,_,t,_,sa,tb,st⟩ := (p _ _).mp h
  rwa [e.2 _ _ _ xi sa,e.2 _ _ _ yj tb]

include U in
theorem liftNear (hX : X ∈ N) (hl : L ∈ N) (d : Shape X D) (e : Injects X L E)
    (p : PushEdges X D E H) (xa : pair x a ∈ E) (yb : pair y b ∈ E) (n : ℕ) :
    Near N D x n y ↔ Near N H a n b := by
  induction n generalizing y b with
  | zero =>
    rw [Near,Near]
    exact ⟨fun eq => (e.1.2 _ (coords e.1 xa).1).unique (eq ▸ yb) xa,
      fun eq => e.2 _ _ _ (eq ▸ yb) xa⟩
  | succ n ih =>
    rw [Near,Near]
    apply or_congr (ih yb)
    constructor
    · rintro ⟨t,_,h,k⟩
      obtain ⟨u,hu,tu⟩ := maps e.1 (d.ends k).1
      exact ⟨u,U.down hl hu,(ih tu).mp h,(liftEdge e p tu yb).mp k⟩
    · rintro ⟨t,_,h,k⟩
      obtain ⟨u,hu,_,_,ut,_⟩ := (p _ _).mp k
      exact ⟨u,U.down hX hu,(ih ut).mpr h,(liftEdge e p ut yb).mpr k⟩

include B U in
theorem pushMap (m : Arrow) (hX : X ∈ N) (hl : L ∈ N) (he : E ∈ N)
    (d : Shape X D) (e : Injects X L E) (p : PushEdges X D E H) :
    MapTest m N omega X D L H E := by
  refine ⟨matchingOf e,fun _ => maps e.1,?_⟩
  intro x hx a ha xa
  refine ⟨?_,?_⟩
  · have hv : Params N (fun _ => E) := fun _ => he
    obtain ⟨R,hr,_,r⟩ := cutPairs U hl hX hv (d := fun i j => pair j i ∈ E)
      (Test.edge U Slot.new Slot.new.up (parameter hv 0).up.up)
    have back : Back N X D x L H a := by
      refine ⟨R,hr,?_,?_⟩
      · intro i hi j hj k hk t ht ij kt
        exact (matchingOf e j hj i hi t ht k hk ((r _ _).mp ij).2.2 ((r _ _).mp kt).2.2).symm
      · intro b hb edge
        obtain ⟨_,_,z,hz,_,zb,_⟩ := (p _ _).mp edge
        exact ⟨z,hz,(liftEdge e p xa zb).mpr edge,(r _ _).mpr ⟨hb,hz,zb⟩⟩
    cases m with
    | ordinary => rfl
    | valency | forest => exact back
  intro y hy b hb yb
  refine ⟨liftEdge e p xa yb,?_⟩
  cases m with
  | ordinary | valency => rfl
  | forest =>
    intro n hn
    obtain ⟨k,rfl⟩ := omega_cases hn
    cases k with
    | zero =>
      have bad {R a b : ZFSet.{u}} : ¬ Steps N R (von 0) a b := by
        rintro ⟨_,_,⟨i,h,_⟩,_⟩
        exact notMem_empty _ h
      exact iff_of_false bad bad
    | succ k =>
      exact (steps_iff B (B.down hX hx) (B.down hX hy) k).trans
        ((liftNear U hX hl d e p xa yb k).trans (steps_iff B (B.down hl ha) (B.down hl hb) k).symm)

end IU1712.Join
end
