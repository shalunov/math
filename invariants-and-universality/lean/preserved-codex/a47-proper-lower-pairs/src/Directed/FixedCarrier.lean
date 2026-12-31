import Directed.FiberJoin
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

def agrees (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (P B R X Y : Real M) :=
  ∀ i t, fit (μ R) (family J F P B R X) i t ↔ fit (μ R) (family J F P B R Y) i t

theorem agreesD (g : DegreeMap J) (h : Coded F) (s : Sampler μ) (P B : Real M)
    (r : RV A x) (a : RV A y) (b : RV A z) :
    D A (fun l => agrees J F μ P B (x l) (y l) (z l)) := by
  apply D.allN
  apply D.allN
  let i := (Num.norm (V.last A)).up
  let t := Num.norm (V.last A.up)
  exact (fitD g h s P B r.up.up a.up.up i t).iff (fitD g h s P B r.up.up b.up.up i t)

theorem agrees_cone (ad : AD M) (g : DegreeMap J) (h : Coded F) (s : Sampler μ)
    (P B R : Real M) : OnCone (fun X => ∀ Y, TLe X Y → agrees J F μ P B R X Y) := by
  let L₀ := fun i T => fit (μ R) (family J F P B R T) (lo i) (hi i)
  have d : ChoiceDef M L₀ := fun i t => fitD g h s P B (RV.const R) t i.lo i.hi
  have r (i X Y) (e : degree X = degree Y) : L₀ i X → L₀ i Y := by
    unfold L₀
    rw [family_eq _ _ _ _ _ e]
    exact id
  obtain ⟨X,p⟩ := freeze ad d r
  refine ⟨X,fun Y v Z q i t => ?_⟩
  simpa only [L₀,lo_cp,hi_cp] using ((p _ v (cp i t)).symm.trans (p _ (v.trans q) _))

theorem fixed_carrier (ad : AD M) (g : DegreeMap J) (h : Coded F) (s : Sampler μ) (P B : Real M) :
    ∃ Q, AE (fun R => ∀ T, TLe (join Q R) T → agrees J F μ P B R (join Q R) T) := by
  let L₀ := fun R X => ∀ Y, TLe X Y → agrees J F μ P B R X Y
  have u : BiRegion M L₀ := by
    intro Γ A _ _ r x
    apply allR
    let y := RV.view (V.last A)
    exact (D.TLe x.up y).imp (agreesD g h s P B r.up x.up y)
  obtain ⟨Q,w⟩ := fairBound ad u (certain (agrees_cone ad g h s P B))
  exact ⟨Q,w.mono fun _ t => t _ (TLe.refl _)⟩

def basis (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (P B Q R : Real M) (i : N M) :=
  minim (fit (μ R) (family J F P B R (join Q R)) (ev i))

theorem basisD (g : DegreeMap J) (h : Coded F) (s : Sampler μ) (P B Q : Real M)
    (r : RV A x) (i : Num A p) : Num A (fun z => basis J F μ P B Q (x z) (p z)) :=
  minD (P:=fun z => fit (μ (x z)) (family J F P B (x z) (join Q (x z))) (ev (p z)))
    (fitD g h s P B r.up ((RV.const Q).join r.up) (i.add i).up (Num.norm (V.last _)))

theorem limitD (g : DegreeMap J) (h : Coded F) (s : Sampler μ) (P B Q : Real M) :
    BiRegion M (fun R => limitSet (basis J F μ P B Q R)) := by
  intro Γ A _ _ r x
  apply D.exN
  apply D.allN
  let n := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.lt n).imp (panelD (basisD g h s P B Q r.up.up n) x.up.up)

end Observation

end Directed
