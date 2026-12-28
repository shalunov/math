import IU1772ThinRows
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


def Skip (t R x i f y : ZFSet.{u}) := x ∈ y ∧
  ∀ j ∈ i, ∀ z ∈ t, pair j z ∈ f → z ∈ y ∧ ∀ a ∈ z, Bounds t R a y

theorem skip_def (W : Space M) (ht : t ∈ M) (rm : R ∈ M) (xm : x ∈ M) (hn : n ∈ M) :
    Defined M n t (Skip t R x) := by
  intro X hx
  have v := (two ht rm).cons xm
  exact relation W (W.prod hn hx) ht v _
    (splitTest W Slot.new.up (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) i f =>
      Skip t R x i f w.1)
      ((Test.mem (parameter v 0).up.up.up.up Slot.new.up.up).and
        (Test.every W Slot.new.up (Test.every W (parameter v 1).up.up.up.up.up
          ((Test.edge W Slot.new.up Slot.new Slot.new.up.up).imp
            ((Test.mem Slot.new Slot.new.up.up.up.up).and
              (Test.every W Slot.new (boundTest W (parameter v 1).up.up.up.up.up.up.up
                (parameter v 2).up.up.up.up.up.up.up Slot.new Slot.new.up.up.up.up.up))))))))

theorem exceed (W : Space M) (ht : t ∈ M) (rt : Regular M t)
    (nt : n ∈ t) (dn : D ∈ n) (hx : x ∈ t) (hy : y ∈ t) :
    ∃ z ∈ t, x ∈ z ∧ y ∈ z := by
  have l := fun {a} (k : a ∈ t) => larger W (W.down ht nt) nt dn ht rt k
  rcases rt.1.1.2.2 _ hx _ hy with e|e|e
  · obtain ⟨z,m,k⟩ := l hy
    exact ⟨z,m,rt.1.1.2.1 _ m _ k _ e,k⟩
  · obtain ⟨z,m,k⟩ := l hy
    exact ⟨z,m,e.symm ▸ k,k⟩
  obtain ⟨z,m,k⟩ := l hx
  exact ⟨z,m,k,rt.1.1.2.1 _ m _ k _ e⟩

theorem reflecting (W : Space M) (ht : t ∈ M) (rt : Regular M t)
    (nt : n ∈ t) (reg : Regular M n) (dn : D ∈ n) (hi : i ∈ D)
    (rm : R ∈ M) (b : Bounded t R) (hx : x ∈ t) :
    ∃ z ∈ Limits t R, Cof M z n ∧ x ∈ z := by
  have hm := W.down ht nt
  have it := high_index W ht rt nt dn
  have o := rt.1.1
  have step (j) (k : j ∈ n) (f) (fm : f ∈ M) (a : Governed j t f (Skip t R x)) :
      ∃ y ∈ t, Skip t R x j f y := by
    obtain ⟨z,m,l⟩ := bounded_func rt (o.1 _ nt _ k) fm a.1
    obtain ⟨w,h,r⟩ := uniform W it rt m rm b
    obtain ⟨v,vt,zv,wv⟩ := exceed W ht rt nt dn m h
    obtain ⟨y,yt,xy,vy⟩ := exceed W ht rt nt dn hx vt
    refine ⟨_,yt,xy,?_⟩
    intro u ku d _ p
    have dz := l _ ku _ p
    refine ⟨o.2.1 _ yt _ vy _ (o.2.1 _ vt _ zv _ dz),?_⟩
    intro j jd x' xt e
    exact o.2.1 _ yt _ vy _ (o.2.1 _ vt _ wv _ (r _ (o.2.1 _ m _ dz _ jd) _ xt e))
  obtain ⟨f,fm,go⟩ := recursive W hm reg.1.1 it (skip_def W ht rm (W.down ht hx) hm) step
  have pairle {j k y v} (kn : k ∈ n) (l : j ∈ k) (p : pair j y ∈ f) (q : pair k v ∈ f) :=
    (go.2 k kn _ q).2 _ l _ (pair_mem_prod.mp (go.1.1 p)).2
      (part_pair.mpr ⟨p,l,(pair_mem_prod.mp (go.1.1 p)).2⟩)
  have asc : Ascending n f := fun _ k _ l _ _ p q => (pairle k l p q).1
  obtain ⟨z,zt,cf,all,co⟩ := limit_ladder W (indexed_part W it o nt) reg dn hi ht rt nt fm go.1 asc
  obtain ⟨y,p,_⟩ := go.1.2 _ dn
  have xz := o.2.1 _ zt _ (all _ _ p) _ (go.2 _ dn _ p).1
  refine ⟨z,mem_sep.mpr ⟨zt,?_,⟨x,xz⟩,?_⟩,cf,xz⟩
  · intro a l
    obtain ⟨_,_,y,k,r⟩ := co a l
    exact ⟨_,all _ _ k,r⟩
  intro a l
  obtain ⟨j,jn,w,g,u⟩ := co a l
  obtain ⟨k,kn,jk⟩ := larger W (W.down hm dn) dn hi hm reg jn
  obtain ⟨v,r,_⟩ := go.1.2 _ kn
  exact fun _ yt m => o.2.1 _ zt _ (all _ _ r) _ ((pairle kn jk g r).2 _ u _ yt m)

theorem closure_club (W : Space M) (ht : t ∈ M) (rt : Regular M t)
    (nt : n ∈ t) (reg : Regular M n) (dn : D ∈ n) (hi : i ∈ D)
    (rm : R ∈ M) (b : Bounded t R) : Club t (Limits t R) := by
  refine ⟨fun _ k => (mem_sep.mp k).1,?_,fun _ => limit_closed rt.1.1⟩
  intro x hx
  obtain ⟨z,k,_,e⟩ := reflecting W ht rt nt reg dn hi rm b hx
  exact ⟨_,k,e⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
