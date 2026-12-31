import Directed.FiniteDefect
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

theorem family_has_vertex (d : AC (law σ) (family J F P B R T)) :
    ∃ X, inFiber J B (join P R) T X := by
  apply byContradiction
  intro v
  have u : law σ (fun _ => False) := d _ (fun _ => D.no _)
    (fun X p => (v ⟨X,p⟩).elim)
  exact (AE.exists_mem u).choose_spec

theorem family_enumerate (ad : AD M) (g : DegreeMap J)
    (e : ∃ X, inFiber J B (join P R) T X) :
    ∃ I, (∀ i, inFiber J B (join P R) T (entry M I i)) ∧
      ∀ X, inFiber J B (join P R) T X → ∃ i, entry M I i = X := by
  let L₀ := fun i X => inFiber J B (join P R) T X ∧
    ∀ Y, inFiber J B (join P R) T Y → Finite.Implements T i (bit Y) → X = Y
  have h : Region M (inFiber J B (join P R) T) :=
    fun x => fiberD g P B (RV.const R) (RV.const T) x
  have r : ChoiceDef M L₀ := by
    intro Γ A _ _ i x
    apply (h x).and
    apply allR
    let y := RV.view (V.last A)
    exact (h y).imp ((Program.implementsD (RV.const T) i.up y).imp (Path.eqD x.up y))
  have z (i) : ∃ X, L₀ i X := by
    by_cases v : ∃ X, inFiber J B (join P R) T X ∧ Finite.Implements T i (bit X)
    · obtain ⟨X,a,q⟩ := v
      exact ⟨X,a,fun Y _ b => Real.by_bit (fun n => (q _ _).mp (b.gives n))⟩
    obtain ⟨X,p⟩ := e
    exact ⟨X,p,fun Y a b => (v ⟨Y,a,b⟩).elim⟩
  obtain ⟨I,l⟩ := real_choice ad r z
  refine ⟨I,fun i => (l i).1,fun X p => ?_⟩
  have v := (join_l _ _).trans ((degree_eq _ _).mp p.2.2).1
  obtain ⟨i,t⟩ := Finite.compile v
  exact ⟨i,(l i).2 X p t⟩

def against (F : Obs M) (σ : Real M → Real M) (I : M.obj) (j n : N M) (H : M.obj) :=
  unionClass F I n (event M H) ∧ ¬ Thin (fun x => ¬event M H (σ x)) (S j)

theorem againstD (d : MapD σ) (h : Coded F) (I : M.obj) (j : N M) :
    ObjFamily M (against F σ I j) := by
  intro Γ A _ _ n v
  apply D.and
  · apply D.allN
    let i := Num.norm (V.last A)
    exact (i.lt n.up).imp (h (entryD (V.const I) i) v.up)
  apply D.neg
  apply coverD (Num.const _)
  exact ((d (RV.view (V.last _))).v.mem v.up.up).neg

end Observation

end Directed
