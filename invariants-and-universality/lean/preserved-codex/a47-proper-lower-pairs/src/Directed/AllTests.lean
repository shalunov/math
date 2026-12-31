import Directed.Protection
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

def selectedTest (X : Real M) (σ : Real M → Real M) (i : N M) (f : Fn M) :=
  Finite.Implements X i f ∧ Computes (bit X) f ∧ priced σ f

def passes (X : Real M) (σ : Real M → Real M) (i : N M) (z : Real M) :=
  ∀ G, selectedTest X σ i (val M G) → rejects (val M G) z

def protectedAt (X : Real M) (σ : Real M → Real M) (z : Real M) :=
  ∀ f, Computes (bit X) f → priced σ f → rejects f z

theorem passesD (u : MapD σ) (X : Real M) : ChoiceDef M (passes X σ) := by
  intro Γ A _ _ i x
  apply D.all
  let f := FnV.rd (V.last A)
  apply D.imp _ (rejectsD f x.up)
  apply D.and _ ((D.comp (RV.const X).bit f).and (pricedD u f))
  apply D.allN
  apply D.allN
  let n := (Num.norm (V.last A.up)).up
  let y := Num.norm (V.last A.up.up)
  exact (Finite.outD X i.up.up.up n y).iff ((f.up.up.call n).eq y)

theorem protected_iff : protectedAt X σ R ↔ ∀ i, passes X σ i R := by
  constructor
  · exact fun h _ _ t => h _ t.2.1 t.2.2
  intro h f a p
  obtain ⟨i,q⟩ := Finite.compile a
  have t := h i (graphOf f)
  rw [a.1.graph.fun_eq] at t
  exact t ⟨q,a,p⟩

theorem protectedR (u : MapD σ) (X : Real M) : Region M (protectedAt X σ) := by
  intro Γ A _ x
  simp only [protected_iff]
  apply D.allN
  exact passesD u X (Num.norm (V.last _)) x.up

theorem protection_all (ad : AD M) (u : MapD σ) (q : AC (idealFull F) (law σ))
    (r : regular F) : OnCone (fun X => F X (protectedAt X σ)) := by
  obtain ⟨C,b⟩ := protection ad u q r
  obtain ⟨B,p⟩ := r.2.2
  refine ⟨join B C,fun X z => ?_⟩
  obtain ⟨τ,s,y⟩ := (p X ((join_l _ _).trans z)).1
  apply (y _ (protectedR u X)).mpr
  let L₀ := fun i t => passes X σ i (τ t)
  have d : ChoiceDef M L₀ := fun i x => passesD u X i (s x)
  apply AE.mono (P:=fun t => ∀ i, L₀ i t) _ (fun _ t => protected_iff.mpr t)
  apply all_fair ad d
  intro i
  by_cases g : ∃ f, selectedTest X σ i f
  · obtain ⟨f,a,c,h⟩ := g
    apply AE.mono ((y _ (rejectsR c.1)).mp (b X ((join_r _ _).trans z) f c h))
    intro t v G w
    have e : val M G = f := funext fun n => (w.1 _ _).mp (a.gives n)
    rwa [e]
  exact certain fun _ G v => (g ⟨_,v⟩).elim

end Observation

end Directed
