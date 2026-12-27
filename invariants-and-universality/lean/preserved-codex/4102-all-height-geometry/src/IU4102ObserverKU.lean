import IU4102ObserverSections
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A U X E R a C g f t B Y Z F₀ θ I o : V}

def FiberAt (p q D x i y : V) : Prop :=
  ∃ r, val p r x ∧ val q r y ∧ row D i r

def fiberAtF (p q D x i y : Nat) : F :=
  ex (both (valF (p+1) 0 (x+1)) (both (valF (q+1) 0 (y+1)) (rowF (D+1) (i+1) 0)))

theorem fiberAtS (s : Nat → V) (p q D x i y : Nat) :
    sat (fiberAtF p q D x i y) s ↔
      FiberAt (s p) (s q) (s D) (s x) (s i) (s y) := by
  simp only [fiberAtF,FiberAt,exS,andS,valS,rowS,push]

def FiberSet (w p q D x i U : V) : Prop :=
  ∀ y, y ∈ U ↔ maps y w w ∧ FiberAt p q D x i y

def fiberSetF (w p q D x i U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (both (mapsF 0 (w+1) (w+1))
    (fiberAtF (p+1) (q+1) (D+1) (x+1) (i+1) 0)))

theorem fiberSetS (s : Nat → V) (w p q D x i U : Nat) :
    sat (fiberSetF w p q D x i U) s ↔
      FiberSet (s w) (s p) (s q) (s D) (s x) (s i) (s U) := by
  simp only [fiberSetF,FiberSet,sat,iffS,andS,mapsS,fiberAtS,push]

/-- Internal section form of Kuratowski--Ulam, with genuine codes for
the dense open domains in the base and each individual section. -/
theorem StreamProduct.sections (H : ZF V) (hw : omega w) (ad : AD w)
    (a : StreamProduct w p q) (tests : RealTests w D) :
    ∃ T, RealTests w T ∧ ∀ x, maps x w w → Passes w T x →
      ∃ S, RealTests w S ∧ ∀ r y, val p r x → val q r y → (Passes w S y ↔ Passes w D r) := by
  obtain ⟨T,gT,good⟩ := a.sectionTests H hw ad tests
  refine ⟨T,gT,?_⟩
  intro x gx pass
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨S,gS,eS⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (FiberSet w p q D x) (fiberSetF 2 3 4 5 6 1 0)
    (push w (push p (push q (push D (fun _ => x))))) (by intros; simp only [fiberSetS,push])
    (by
      intro i iw
      obtain ⟨U,e⟩ := sep H X (FiberAt p q D x i)
        (fiberAtF 1 2 3 4 5 0) (push p (push q (push D (push x (fun _ => i)))))
        (by intro; simp only [fiberAtS,push])
      have t : FiberSet w p q D x i U := fun y => (e y).trans (and_congr (hX y) Iff.rfl)
      refine ⟨U,⟨fun y yu => ((t y).mp yu).1,?_,?_⟩,
        fun V' => ⟨fun h => ext H fun y => (h y).trans (t y).symm,fun eq => eq.symm ▸ t⟩⟩
      · intro y yu
        obtain ⟨_,r,rx,ry,V',iV,rV⟩ := (t y).mp yu
        obtain ⟨k,kw,op⟩ := (typed tests iV).2.2.1 r rV
        refine ⟨k,kw,?_⟩
        intro v gv eq
        obtain ⟨s,sx,sv⟩ := a.pair x v gx gv
        have rs := (a.prefixEq r s x y x v k rx ry sx sv kw).mpr ⟨.refl _ _,eq⟩
        exact (t v).mpr ⟨gv,s,sx,sv,V',iV,op s (typed a.fst sx).1 rs⟩
      · intro y k gy kw
        obtain ⟨h,hy⟩ := pastExists H y k
        obtain ⟨r,v,rx,rv,hv,ir⟩ := good x pass i y k h iw gy kw hy
        have gv := (typed a.snd rv).2
        have pre := pastEq H gv (pastMaps gy ((omegaOrd H hw).1 k kw) hy) hv
        exact ⟨v,gv,fun n m nk => ⟨fun ny => valSub hv ((valPast hy).mpr ⟨nk,ny⟩),
          fun nv => valSub (pastSub hy) ((valPast pre).mpr ⟨nk,nv⟩)⟩,(t v).mpr ⟨gv,r,rx,rv,ir⟩⟩)
  refine ⟨S,gS,?_⟩
  intro r y rx ry
  constructor
  · intro sy i iw
    obtain ⟨U,iU,yu⟩ := sy i iw
    obtain ⟨_,r',rx',ry',ir⟩ := (((eS i U).mp iU).2 y).mp yu
    exact (a.uniquePair H hw rx' ry' rx ry) ▸ ir
  · intro dr i iw
    obtain ⟨U,iU⟩ := total gS iw
    exact ⟨U,iU,(((eS i U).mp iU).2 y).mpr ⟨(typed a.snd ry).2,r,rx,ry,dr i iw⟩⟩


end IU4102.Native
