import Directed.MeasureClass
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

def closeTo (σ : Real M → Real M) (D₀ : FullClass M) (i : N M) (I : M.obj) :=
  D₀ (event M I) ∧ approx (fun x => event M I (σ x)) (panel (lo i)) (hi i)

theorem closeToD (a : MapD σ) (b : classD D₀) : ObjFamily M (closeTo σ D₀) := by
  intro Γ A _ _ i v
  apply (b v).and
  apply coverD i.hi
  let x := RV.view (V.last A.up)
  exact (((a x).v.mem v.up.up).iff (panelD i.lo.up.up x)).neg

theorem dense_sequence (dc : DC M) (a : MapD σ) (b : classD D₀) (c : FilterLaw D₀) :
    ∃ G, ∀ i, D₀ (event M (terms M G i)) ∧
      ((∃ I, M.mem I (events M) ∧ closeTo σ D₀ i I) → closeTo σ D₀ i (terms M G i)) := by
  let L₀ := fun i I => D₀ (event M I) ∧
      ((∃ I, M.mem I (events M) ∧ closeTo σ D₀ i I) → closeTo σ D₀ i I)
  have d : ObjFamily M L₀ := by
    intro Γ A _ _ i v
    apply (b v).and
    apply D.imp _ (closeToD a b i v)
    apply D.ex
    exact ((V.last _).mem (V.const _)).and (closeToD a b i.up (V.last _))
  have e (i) : ∃ I, M.mem I (events M) ∧ L₀ i I := by
    by_cases t : ∃ I, M.mem I (events M) ∧ closeTo σ D₀ i I
    · obtain ⟨I,m,h⟩ := t
      exact ⟨I,m,h.1,fun _ => h⟩
    obtain ⟨I,m,r⟩ := normalized (univR M)
    exact ⟨I,m,by rw [r]; exact c.full,fun s => (t s).elim⟩
  obtain ⟨G,p⟩ := select_objects dc d e
  exact ⟨G,fun i => (p i).2⟩

/-- Least full event in the measure algebra of an arbitrary reference law.
No absolute-continuity assumption is needed for the minimum. -/
theorem least_full (ad : AD M) (dc : DC M) (a : MapD σ) (b : classD D₀)
    (c : FilterLaw D₀) : ∃ E, Region M E ∧ carrier σ D₀ E := by
  obtain ⟨G,p⟩ := dense_sequence dc a b c
  refine ⟨intersection M G,intersectionR M G,c.count G (fun i => (p i).1),?_⟩
  intro E e y k
  obtain ⟨I,m,rfl⟩ := normalized e
  obtain ⟨t,w⟩ := approximated (E:=fun x => event M I (σ x)) ad (fun x => e (a x)) (S k)
  have z : closeTo σ D₀ (cp t (S k)) I := by
    simp only [closeTo,lo_cp,hi_cp]
    exact ⟨y,w⟩
  have v := ((p _).2 ⟨I,m,z⟩).2
  simp only [lo_cp,hi_cp] at v
  apply Thin.sub (v.next w.symm)
  exact fun _ d h => d fun l => h.mp (l _)

end Observation

end Directed
