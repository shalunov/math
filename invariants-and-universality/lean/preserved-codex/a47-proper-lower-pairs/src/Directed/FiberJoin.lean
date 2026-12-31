import Directed.CarrierLimit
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

def family (J : Real M → M.obj) (F : Obs M) (P B R T : Real M) : FullClass M :=
  fun E => ∀ X, inFiber J B (join P R) T X → F X E

theorem fiberD (g : DegreeMap J) (P B : Real M) (r : RV A x) (t : RV A y) (b : RV A z) :
    D A (fun a => inFiber J B (join P (x a)) (y a) (z a)) :=
  let d := (RV.const P).join r
  (D.TLe (RV.const B) b).and (((g.1.graph b).eq (V.degree d)).and
    ((V.degree (b.join d)).eq (V.degree t)))

theorem familyD (g : DegreeMap J) (h : Coded F) (P B : Real M) (r : RV A x) (t : RV A y)
    (e : IU823FO.V A v) : D A (fun a => family J F P B (x a) (y a) (event M (v a))) := by
  apply allR
  let b := RV.view (V.last A)
  exact (fiberD g P B r.up t.up b).imp (h b e.up)

theorem family_filter (ad : AD M)
    (p : ∀ X, TLe B X → probability (F X)) :
    FilterLaw (family J F P B R T) where
  full := fun X b => ((p X b.1).filter ad).full
  count := fun G a X b => ((p X b.1).filter ad).count G (fun i => a i X b)
  inter := fun _ _ d e a y X b => ((p X b.1).filter ad).inter _ _ d e (a X b) (y X b)
  upward := fun _ _ d e a y X b => ((p X b.1).filter ad).upward _ _ d e (a X b) y

theorem family_eq (J : Real M → M.obj) (F : Obs M) (P B R : Real M) (t : degree X = degree Y) :
    family J F P B R X = family J F P B R Y := by
  unfold family inFiber
  rw [t]

theorem carrier_coded :
    carrier σ D₀ E ↔ D₀ E ∧ ∀ G : M.obj, D₀ (event M G) →
      AE (fun t => E (σ t) → event M G (σ t)) := by
  constructor
  · exact fun h => ⟨h.1,fun _ => h.2 _ (eventD _ _)⟩
  rintro ⟨p,u⟩
  refine ⟨p,fun G d => ?_⟩
  obtain ⟨G,rfl⟩ := coded_event d
  exact u G

theorem carrierD (g : DegreeMap J) (h : Coded F) (s : Sampler μ) (P B : Real M)
    (r : RV A x) (t : RV A y) (e : IU823FO.V A v) :
    D A (fun a => carrier (μ (x a)) (family J F P B (x a) (y a)) (event M (v a))) := by
  simp only [carrier_coded]
  apply (familyD g h P B r t e).and
  apply D.all
  apply (familyD g h P B r.up t.up (V.last _)).imp
  apply aeD
  let z := s r.up.up.up.up (RV.view (V.last A.up.up.up))
  exact (z.v.mem e.up.up.up.up).imp (z.v.mem (V.last A).up.up.up)

theorem fitD (g : DegreeMap J) (h : Coded F) (s : Sampler μ) (P B : Real M)
    (r : RV A x) (t : RV A y) (j : Num A p) (i : Num A q) :
    D A (fun a => fit (μ (x a)) (family J F P B (x a) (y a)) (p a) (q a)) := by
  apply D.ex
  apply (carrierD g h s P B r.up t.up (V.last _)).and
  apply coverD j.s.up
  let z := s r.up.up.up (RV.view (V.last A.up.up))
  exact ((z.v.mem (V.last A).up.up).iff (panelD i.up.up.up z)).neg

end Observation

end Directed
