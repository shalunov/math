import IU4102ObserverProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A U X E R a C g f t B Y Z F₀ θ I o : V}

def FiberIndex (w I z o J n i h : V) : Prop :=
  ∃ j, PairNumber I z o n i j ∧ val J h j ∧ ∃ y k, maps y w w ∧ k ∈ w ∧ past y k h

def fiberIndexF (w I z o J n i h : Nat) : F :=
  ex (both (ex (both (valF (I+2) 0 (n+2)) (both (valF 0 (z+2) (i+2)) (valF 0 (o+2) 1))))
    (both (valF (J+1) (h+1) 0) (ex (ex (both (mapsF 1 (w+3) (w+3))
      (both (.mem 0 (w+3)) (pastF 1 0 (h+3))))))))

theorem fiberIndexS (s : Nat → V) (w I z o J n i h : Nat) :
    sat (fiberIndexF w I z o J n i h) s ↔
      FiberIndex (s w) (s I) (s z) (s o) (s J) (s n) (s i) (s h) := by
  simp only [fiberIndexF,FiberIndex,exS,andS,PairNumber,valS,mapsS,sat,pastS,push]

def FiberDemand (w I z o J p q D n x : V) : Prop :=
  maps x w w ∧ ∀ i h, FiberIndex w I z o J n i h → FiberHit p q D i h x

def fiberDemandF (w I z o J p q D n x : Nat) : F :=
  both (mapsF x w w) (.all (.all (.imp (fiberIndexF (w+2) (I+2) (z+2) (o+2) (J+2) (n+2) 1 0)
    (fiberHitF (p+2) (q+2) (D+2) 1 0 (x+2)))))

theorem fiberDemandS (s : Nat → V) (w I z o J p q D n x : Nat) :
    sat (fiberDemandF w I z o J p q D n x) s ↔
      FiberDemand (s w) (s I) (s z) (s o) (s J) (s p) (s q) (s D) (s n) (s x) := by
  simp only [fiberDemandF,FiberDemand,andS,mapsS,sat,fiberIndexS,fiberHitS,push]

def FiberDemandSet (w I z o J p q D n U : V) : Prop :=
  ∀ x, x ∈ U ↔ FiberDemand w I z o J p q D n x

def fiberDemandSetF (w I z o J p q D n U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (fiberDemandF (w+1) (I+1) (z+1) (o+1) (J+1) (p+1) (q+1) (D+1) (n+1) 0))

theorem fiberDemandSetS (s : Nat → V) (w I z o J p q D n U : Nat) :
    sat (fiberDemandSetF w I z o J p q D n U) s ↔
      FiberDemandSet (s w) (s I) (s z) (s o) (s J) (s p) (s q) (s D) (s n) (s U) := by
  simp only [fiberDemandSetF,FiberDemandSet,sat,iffS,fiberDemandS,push]

theorem StreamProduct.sectionTests (H : ZF V) (hw : omega w) (ad : AD w)
    (a : StreamProduct w p q) (tests : RealTests w D) :
    ∃ T, RealTests w T ∧ ∀ x, Passes w T x →
      ∀ i y k h, i ∈ w → maps y w w → k ∈ w → past y k h → FiberHit p q D i h x := by
  obtain ⟨J,gJ,ij⟩ := historyIndex H hw ad
  obtain ⟨I,z,o,pn⟩ := pairNumberingExists H hw ad
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨T,gT,eT⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (FiberDemandSet w I z o J p q D) (fiberDemandSetF 2 3 4 5 6 7 8 9 1 0)
    (push w (push I (push z (push o (push J (push p (push q (fun _ => D)))))))) (by intros; simp only [fiberDemandSetS,push])
    (by
      intro n nw
      obtain ⟨U,e⟩ := sep H X (FiberDemand w I z o J p q D n)
        (fiberDemandF 1 2 3 4 5 6 7 8 9 0) (push w (push I (push z (push o (push J (push p (push q (push D (fun _ => n)))))))))
        (by intro; simp only [fiberDemandS,push])
      have t : FiberDemandSet w I z o J p q D n U := fun x =>
        (e x).trans (and_iff_right_of_imp fun p => (hX x).mpr p.1)
      refine ⟨U,⟨fun x xu => ((t x).mp xu).1,?_⟩,
        fun V' => ⟨fun h => ext H fun x => (h x).trans (t x).symm,fun eq => eq.symm ▸ t⟩⟩
      by_cases ran : ∃ i h, FiberIndex w I z o J n i h
      · obtain ⟨i,h,ind⟩ := ran
        obtain ⟨j,num,hj,y,k,gy,kw,hy⟩ := ind
        have pack {x : V} (gx : maps x w w) (hit : FiberHit p q D i h x) : x ∈ U := by
          apply (t x).mpr
          refine ⟨gx,?_⟩
          rintro i' h' ⟨j',num',hj',_⟩
          obtain ⟨rfl,rfl⟩ := pn.unique n i j i' j' num num'
          exact (ij h h' j hj hj') ▸ hit
        constructor
        · intro x xu
          obtain ⟨l,lw,op⟩ := a.hitOpen tests
            (((t x).mp xu).2 i h ⟨j,num,hj,y,k,gy,kw,hy⟩)
          exact ⟨l,lw,fun v gv eq => pack gv (op v gv eq)⟩
        · intro x l gx lw
          obtain ⟨i',j',iw,_,num'⟩ := pn.decode n nw
          have iw' := (pn.unique n i' j' i j num' num).1 ▸ iw
          obtain ⟨u,gu,eq,hit⟩ := a.hitDense H hw tests iw' hy gy kw gx lw
          exact ⟨u,gu,eq,pack gu hit⟩
      · have all {x : V} (gx : maps x w w) : x ∈ U :=
          (t x).mpr ⟨gx,fun i h ind => (ran ⟨i,h,ind⟩).elim⟩
        exact ⟨fun _ _ => ⟨n,nw,fun _ gv _ => all gv⟩,
          fun x k gx _ => ⟨x,gx,.refl _ _,all gx⟩⟩)
  refine ⟨T,gT,?_⟩
  intro x pass i y k h iw gy kw hy
  obtain ⟨j,hj⟩ := total gJ (show history w h from
    ⟨k,kw,pastMaps gy ((omegaOrd H hw).1 k kw) hy⟩)
  obtain ⟨n,nw,num⟩ := pn.encode i j iw (typed gJ hj).2
  obtain ⟨U,nU,xU⟩ := pass n nw
  exact ((((eT n U).mp nU).2 x).mp xU).2 i h ⟨j,num,hj,y,k,gy,kw,hy⟩


end IU4102.Native
