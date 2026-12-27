import IU4102ObserverDensity
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A : V}

def Demand (w J S n x : V) : Prop :=
  ∀ i h, val J h n → maps h i w → ReplyTest w J S i h x

def demandF (w J S n x : Nat) : F :=
  .all (.all (.imp (valF (J+2) 0 (n+2)) (.imp (mapsF 0 1 (w+2))
    (.imp (traceAgreesF (J+2) 0 (x+2)) (ex (replyFitsF (w+3) (J+3) (S+3) (x+3) 2 1 0))))))

theorem demandS (s : Nat → V) (w J S n x : Nat) :
    sat (demandF w J S n x) s ↔
      Demand (s w) (s J) (s S) (s n) (s x) := by
  simp only [demandF,Demand,sat,valS,mapsS,ReplyTest,traceAgreesS,exS,replyFitsS,push]

def DemandSet (w J S n D : V) : Prop :=
  ∀ x, x ∈ D ↔ maps x w w ∧ Demand w J S n x

def demandSetF (w J S n D : Nat) : F :=
  .all (iffF (.mem 0 (D+1)) (both (mapsF 0 (w+1) (w+1))
    (demandF (w+1) (J+1) (S+1) (n+1) 0)))

theorem demandSetS (s : Nat → V) (w J S n D : Nat) :
    sat (demandSetF w J S n D) s ↔
      DemandSet (s w) (s J) (s S) (s n) (s D) := by
  simp only [demandSetF,DemandSet,sat,iffS,andS,mapsS,demandS,push]

def RealOpen (w D : V) : Prop :=
  ∀ x, x ∈ D → ∃ k, k ∈ w ∧ ∀ y, maps y w w → SameWord x y k → y ∈ D

def RealDense (w D : V) : Prop :=
  ∀ x k, maps x w w → k ∈ w → ∃ y, maps y w w ∧ SameWord x y k ∧ y ∈ D

def RealTests (w D : V) : Prop :=
  graph D (el w) (fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U)

def Passes (w D x : V) : Prop := ∀ n, n ∈ w → row D n x

theorem MoveIndex.requirement (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (gs : strategy w s) (nw : n ∈ w) (test : DemandSet w J s n D) :
    RealOpen w D ∧ RealDense w D := by
  by_cases range : ∃ h, val J h n
  · obtain ⟨h,hn⟩ := range
    obtain ⟨i,iw,gh⟩ := (typed index.table hn).1
    have exactAt {x : V} (gx : maps x w w) (ok : ReplyTest w J s i h x) : x ∈ D := by
      refine (test x).mpr ⟨gx,?_⟩
      intro j p pn gp
      have eq := index.distinct p h n pn hn
      subst p
      have eq' := domEq H gp gh
      subst j
      exact ok
    constructor
    · intro x xd
      obtain ⟨k,kw,open'⟩ := index.replyOpen H hw gs iw gh (((test x).mp xd).2 i h hn gh)
      exact ⟨k,kw,fun y gy same => exactAt gy (open' y same)⟩
    · intro x k gx kw
      obtain ⟨y,gy,eq,ok⟩ := index.replyDense H hw gs iw gh gx kw
      exact ⟨y,gy,eq,exactAt gy ok⟩
  · have all {x : V} (gx : maps x w w) : x ∈ D :=
      (test x).mpr ⟨gx,fun _ h hn => (range ⟨h,hn⟩).elim⟩
    exact ⟨fun _ _ => ⟨n,nw,fun _ gy _ => all gy⟩,fun x k gx _ => ⟨x,gx,.refl x k,all gx⟩⟩

theorem MoveIndex.tests (H : ZF V) (index : MoveIndex w J) (hw : omega w)
    (gs : strategy w s) :
    ∃ D, RealTests w D ∧ ∀ x, maps x w w → (Passes w D x ↔ ReplyDomain w J s x) := by
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨D,gD,eD⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (DemandSet w J s) (demandSetF 2 3 4 1 0)
    (push w (push J fun _ => s)) (by intros; simp only [demandSetS,push])
    (by
      intro n nw
      obtain ⟨U,e⟩ := sep H X (Demand w J s n) (demandF 1 2 3 4 0)
        (push w (push J (push s fun _ => n))) (by intro; simp only [demandS,push])
      have test : DemandSet w J s n U := fun x => (e x).trans (and_congr (hX x) Iff.rfl)
      exact ⟨U,⟨fun x xu => ((test x).mp xu).1,index.requirement H hw gs nw test⟩,
        fun V' => ⟨fun h => ext H fun x => (h x).trans (test x).symm,fun eq => eq.symm ▸ test⟩⟩)
  refine ⟨D,gD,?_⟩
  intro x gx
  constructor
  · intro pass i h iw gh
    obtain ⟨n,hn⟩ := total index.table (show history w h from ⟨i,iw,gh⟩)
    obtain ⟨U,nU,xU⟩ := pass n (typed index.table hn).2
    exact ((((eD n U).mp nU).2 x).mp xU).2 i h hn gh
  · intro gen n nw
    obtain ⟨U,nU⟩ := total gD nw
    refine ⟨U,nU,(((eD n U).mp nU).2 x).mpr ⟨gx,?_⟩⟩
    intro i h hn gh
    obtain ⟨j,jw,gj⟩ := (typed index.table hn).1
    exact gen i h ((domEq H gj gh) ▸ jw) gh


end IU4102.Native
