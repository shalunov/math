import Refinement1795

/-! Local calculations for group diagrams. The input data are phrased
in terms of basic opens, products, translations and uniform refinement.
There is no input test, quotient, list of decoders or covering assertion. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 
namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)
  {L : List S.{u}} {host arg key seq token argSlot time value : S.{u}}

variable {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] {e : S.{u}}

def separating (h e : S.{u}) :=
  ∃ s ∈ C.streams, (∀ i ∈ O, ∃ j ∈ K, pairSet i j ∈ s ∧ H.basic h j e) ∧
    H.allPts h fun x => H.allPts h fun y => H.close O K h s x y → x.Equiv y

structure Basis (h e : S.{u}) : Prop where
  unitIn : e ∈ H.pool
  pt : H.pt h e
  one : H.one h e
  right : H.allPts h fun x => H.mul h x e x
  cancel : ∀ u ∈ H.pool, H.one h u → ∀ z ∈ H.pool, H.pt h z → H.mul h u z u → z.Equiv u
  product : H.allPts h fun x => H.allPts h fun y =>
    H.allPts h fun z => H.allPts h fun w => H.mul h x y z → H.mul h x y w → z.Equiv w
  translates : H.allPts h (H.refines K h)
  square : ∀ j ∈ K, H.basic h j e → ∃ a ∈ K, H.basic h a e ∧
    H.allPts h fun y => H.allPts h fun x =>
      H.basic h a y → H.near h a y x → H.basic h j x
  alternatives : H.separating C h e ∨ H.uniform K h e

theorem reflexiveClose (g : H.Basis C host e)
    (b : ∀ i ∈ O, ∃ j ∈ K, pairSet i j ∈ seq ∧ H.basic host j e) :
    H.allPts host fun x => H.close O K host seq x x := by
  intro x hx px i hi
  obtain ⟨j,hj,p,r⟩ := b i hi
  exact ⟨j,hj,p,e,g.unitIn,g.pt,r,g.right _ hx px⟩

theorem sepParallel (g : H.Basis C host e)
    (refl : H.allPts host fun x => H.close O K host seq x x)
    (sep : H.allPts host fun x => H.allPts host fun y => H.close O K host seq x y → x.Equiv y) :
    H.Parallel O K host seq ∧ H.compatibleProducts O K host seq := by
  have iffEq (x) (hx : x ∈ H.pool) (px : H.pt host x) (y) (hy : y ∈ H.pool) (py : H.pt host y) :
      H.close O K host seq x y ↔ x.Equiv y := by
    refine ⟨sep x hx px y hy py,fun u i hi => ?_⟩
    obtain ⟨b,hb,p,z,hz,t,v,a⟩ := refl _ hx px i hi
    exact ⟨b,hb,p,z,hz,t,v,(PSet.Mem.congr_left
      (pairSet_congr (.refl _) (pairSet_congr (.refl _) u))).mp a⟩
  constructor
  · intro x hx px y hy py u z hz pz
    have a := sep x hx px y hy py u
    rw [iffEq x hx px z hz pz,iffEq y hy py z hz pz]
    exact ⟨fun r => a.symm.trans r,fun r => a.trans r⟩
  intro x hx px y hy py z hz pz x' hx' px' y' hy' py' z' hz' pz' u v a b
  have ex := sep _ hx px _ hx' px' a
  have ey := sep _ hy py _ hy' py' b
  exact (iffEq z hz pz z' hz' pz').mpr
    (g.product x' hx' px' y' hy' py' z hz pz z' hz' pz'
      ((PSet.Mem.congr_left (pairSet_congr (pairSet_congr (.refl _) ex)
        (pairSet_congr ey (.refl _)))).mp u) v)

def useful (O K h e outer j s : S.{u}) :=
  H.basic h j e ∧ H.test O K h j s ∧ H.Parallel O K h s ∧ H.compatibleProducts O K h s ∧
    (H.allPts h fun x => H.close O K h s x x) ∧
    H.allPts h fun x => (H.basic h j x → H.accepts O K h j s x) ∧
      (H.accepts O K h j s x → H.basic h outer x)

theorem chooseTest (c : Frame V m) (N : Clock O) (ord : PresentedOrdinal K ι) (hh : host ∈ V)
    (g : H.Basis C host e) {outer : S.{u}} (ho : outer ∈ K) (op : H.basic host outer e) :
    ∃ j ∈ K, ∃ s ∈ C.streams, H.useful O K host e outer j s := by
  rcases g.alternatives with ⟨s,hs,b,sep⟩ | uniform
  · have r := H.reflexiveClose C g b
    obtain ⟨p,q⟩ := H.sepParallel C g r sep
    refine ⟨outer,ho,s,hs,op,⟨e,g.unitIn,g.pt,g.one,op,r _ g.unitIn g.pt⟩,p,q,r,
      fun x hx px => ⟨fun h => ⟨x,hx,px,h,r _ hx px⟩,?_⟩⟩
    rintro ⟨y,hy,py,w,u⟩
    exact (PSet.Mem.congr_left (pairSet_congr (.refl _) (sep y hy py x hx px u))).mp w
  obtain ⟨j,hj,bj,d⟩ := g.square _ ho op
  obtain ⟨s,hs,a,b⟩ := H.refining C c N ord hh (c.down H.poolIn g.unitIn) hj bj uniform
  have f := (C.funs _ (c.down C.streamsIn hs)).mp hs
  have r := H.reflexiveClose C g (seq := s) fun i hi => by
    obtain ⟨k,hk,w,t,_⟩ := b _ hi
    exact ⟨k,hk,w,t⟩
  obtain ⟨p,q⟩ := H.fineParallel f b
  refine ⟨j,hj,s,hs,bj,⟨e,g.unitIn,g.pt,g.one,bj,r _ g.unitIn g.pt⟩,p,q,r,
    fun x hx px => ⟨fun h => ⟨x,hx,px,h,r _ hx px⟩,?_⟩⟩
  rintro ⟨y,hy,py,w,u⟩
  exact d y hy py x hx px w (H.closeAt f (N.mem 0) hj a u)

theorem quotientTest (c : Frame V m) (N : Clock O) (ord : PresentedOrdinal K ι) (hh : host ∈ V)
    (g : H.Basis C host e) {outer : S.{u}} (ho : outer ∈ K) (op : H.basic host outer e) :
    ∃ j ∈ K, ∃ s ∈ C.streams, ∃ a ∈ K, C.label j s a ∧ H.useful O K host e outer j s ∧
      ∃ src tgt π, H.Target O K host s src tgt π := by
  obtain ⟨j,hj,s,hs,u⟩ := H.chooseTest C c N ord hh g ho op
  obtain ⟨a,ha,h⟩ := C.hasLabel c hj hs
  exact ⟨j,hj,s,hs,a,ha,h,u,H.smallTarget C c ord hh hj hs u.2.1 g.cancel g.translates u.2.2.1⟩

end Hosts

end IU1795.Ordinary
end
