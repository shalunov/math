import CohenInternal.Obstruction
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Representation (indexed indexedD)
open Listing.Path (eqD timeD)

def Fiber (p : Op M) (B X g : Real M) := run p (graph (join B g)) = graph X
theorem fiberD (p : Op M) (B : Real M) {x g : Γ → Real M} (u : RV C x) (v : RV C g) :
    D C (fun t => Fiber p B (x t) (g t)) :=
  eqD (Listing.runD p (Listing.graphD ((RV.const B).join v))) (Listing.graphD u)

/-- A fixed nonmeager output can be computed by searching for finite
evidence in a cylinder. The program need not halt away from the fiber. -/
theorem fiber_below (h : Typical w (Fiber p B X)) : TLe X B := by
  obtain ⟨d,t⟩ := realize (projectC p ident (kon w))
  apply graph_iff.mp
  refine ⟨d,Real.by_mem fun i => ?_⟩
  rw [← bit_one,← bit_one,t,acceptedC_iff]
  constructor
  · intro v
    obtain ⟨g,c,a⟩ := typical_meets p i v h
    rw [← show run p (graph (join B g)) = graph X from c,run_spec]
    exact a
  intro u
  obtain ⟨U,b,c⟩ := h
  obtain ⟨g,z,y⟩ := dense_meets b w
  refine ⟨g,z,?_⟩
  rw [← run_spec,show run p (graph (join B g)) = graph X from c g y z]
  exact u

theorem avoid_fiber (ad : AD M) (p : Op M) (B X : Real M) :
    Usually (fun g => Fiber p B X g → TLe X B) := by
  by_cases b : TLe X B
  · obtain ⟨D₀,t,_⟩ := IU821FO.bank (kon (o:=Null M) 0).1
    exact ⟨D₀,t,fun _ _ _ => b⟩
  have h : Usually (fun g => ¬Fiber p B X g) := by
    apply byContradiction
    intro a
    obtain ⟨w,v⟩ := category_local ad (P₁:=Fiber p B X)
      (fun g => fiberD p B (RV.const _) g) a
    exact b (fiber_below v)
  exact h.mono fun _ v e => (v e).elim

/-- Simultaneous avoidance for any sequence of real outputs coded in M. -/
theorem avoid_sequence (ad : AD M) (p : Op M) (B : Real M) (T : M.obj) :
    Usually (fun g => ∀ i, Fiber p B (atTime M T i) g → TLe (atTime M T i) B) := by
  apply dense_inter ad (P:=fun i g => Fiber p B (atTime M T i) g → TLe (atTime M T i) B)
  · intro Γ C I X j g
    let r := timeD (V.const T) j
    exact (fiberD p B r g).imp (D.TLe r (RV.const _))
  exact fun _ => avoid_fiber ad _ _ _

theorem fresh_output (ad : AD M) (d : Typical w P₁)
    (f : ∀ g, P₁ g → ∃ X, Fiber p B X g ∧ ¬TLe X B) (T : M.obj) :
    ∃ g X, InCyl g w ∧ P₁ g ∧ Fiber p B X g ∧ ∀ i, X ≠ atTime M T i := by
  obtain ⟨U,b,y⟩ := d
  obtain ⟨V,c,x⟩ := avoid_sequence ad p B T
  obtain ⟨D₀,t,q⟩ := combine_dense b c
  obtain ⟨g,m,l⟩ := dense_meets t w
  have v := y g (q _ l).1 m
  obtain ⟨X,h,z⟩ := f _ v
  refine ⟨g,X,m,v,h,fun i e => ?_⟩
  subst X
  exact z (x g (q _ l).2 i h)

end CohenWords.Internal
