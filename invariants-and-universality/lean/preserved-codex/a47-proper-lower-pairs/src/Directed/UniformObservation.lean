import Directed.BorelVersion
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

variable {ν : Real M → Real M → Real M}

theorem law_eq {τ : Real M → Real M} (h : AE (fun x => σ x = τ x)) : Same (law σ) (law τ) := by
  intro E _
  exact ⟨fun t => AE.mono (AE.both h t) fun _ v => v.1 ▸ v.2,
    fun t => AE.mono (AE.both h t) fun _ v => v.1.symm ▸ v.2⟩

theorem routed_family (ad : AD M) (g : DegreeMap J) (s : Sampler μ) (h : Coded F)
    (e : AE (fun R => AE (fun x => μ (route (safe U) R) x = ν R x)))
    (a : AE (fun R => ∀ T, TLe (join Q (join P R)) T →
      Same (family J F P B R T) (law (μ R)))) :
    AE (fun R => ∀ T, TLe (join Q (join P R)) T →
      Same (family J F P B R T) (law (ν R))) := by
  let E₀ := fun R => ∀ T, TLe (join Q (join P R)) T → ∀ G : M.obj,
    family J F P B R T (event M G) ↔ law (μ R) (event M G)
  have r : Region M E₀ := by
    intro Γ A _ x
    apply allR
    let t := RV.view (V.last A)
    apply (D.TLe ((RV.const Q).join ((RV.const P).join x.up)) t).imp
    apply D.all
    let z := V.last A.up
    apply (familyD g h P B x.up.up t.up z).iff
    apply aeD
    exact (s x.up.up.up.up.up (RV.view (V.last _))).v.mem z.up.up.up
  have b : AE E₀ := a.mono fun _ u T v G => u T v _ (eventD M G)
  apply (e.both (route_pull ad r b (safe U))).mono
  rintro R ⟨w,v⟩ T t
  apply Same.trans _ (law_eq w)
  intro E d
  obtain ⟨G,rfl⟩ := coded_event d
  have y := join_congr P (route_degree (safe U) R)
  have l := ((degree_eq _ _).mp (join_congr Q y)).1.trans t
  have z := v T l G
  unfold family inFiber at z ⊢
  simp only [y,join_congr _ y] at z
  exact z

def representsAbove (J : Real M → M.obj) (F : Obs M)
    (ν : Real M → Real M → Real M) (P B : Real M) :=
  ∃ Q, AE (fun R => ∀ T, TLe (join Q (join P R)) T →
    Same (family J F P B R T) (law (ν R)))

theorem uniform_observation (ad : AD M) (dc : DC M) (g : DegreeMap J) (h : Coded F)
    (s : Sampler μ) (p : ∀ X, TLe C X → probability (F X))
    (d : dominated J F μ P C) (m : represented J F μ P) :
    ∃ ν, BorelSampler ν ∧ ∃ w : Fn M, Inside w ∧ (∀ j, 0 < w j) ∧
      ∃ D, TLe C D ∧ ∀ B, TLe D B →
        representsAbove J F ν P B ∧ Available J F ν w P B := by
  obtain ⟨U,D,w,y,_,u,t,q,b⟩ := observation_widths ad dc g h s p d m
  obtain ⟨ν,v,e⟩ := version_sampler (μ:=fun R => μ (route (safe U) R)) ad q
  refine ⟨ν,v,w,u,t,D,y,fun B z => ⟨?_,version_available (μ:=fun R => μ (route (safe U) R)) e (b B z)⟩⟩
  have l := y.trans z
  obtain ⟨Q,a⟩ := full_family ad dc g h s (B:=B) (fun X a => p X (l.trans a))
    (fun X a => d X (l.trans a)) m
  exact ⟨Q,routed_family ad g s h e a⟩

end Observation

end Directed
