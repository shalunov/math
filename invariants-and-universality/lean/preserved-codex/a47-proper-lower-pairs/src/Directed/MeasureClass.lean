import Directed.ObjectSequence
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

def events (M : Model) := M.power (M.power M.omega)

/-- A model event always has a code in the fixed event space. -/
theorem normalized (d : Region M E) : ∃ I, M.mem I (events M) ∧ event M I = E := by
  obtain ⟨I,t⟩ := sep (M.power M.omega) (d (RV.view (V.root M)))
  refine ⟨I,(M.power_spec _ _).mpr (fun _ v => ((t _).mp v).1),
    funext fun x => propext ?_⟩
  unfold event
  rw [t,view_eq]
  exact ⟨And.right,fun e => ⟨(M.power_spec _ _).mpr x.sub,e⟩⟩

def law (σ : Real M → Real M) : FullClass M := fun E => AE (fun x => E (σ x))

/-- Individual representatives need not be selected as the degree varies. -/
def probability (D₀ : FullClass M) :=
  ∃ σ, MapD σ ∧ Same D₀ (law σ)

def classD (D₀ : FullClass M) := ∀ {Γ : Type u} {A : Ctx M Γ} {v : Γ → M.obj},
  IU823FO.V A v → D A (fun z => D₀ (event M (v z)))

def intersection (M : Model) (G : M.obj) (x : Real M) :=
  ∀ i, event M (terms M G i) x

theorem intersectionR (M : Model) (G : M.obj) : Region M (intersection M G) := by
  intro Γ A _ x
  apply D.allN
  exact x.up.v.mem (termsD (V.const _) (Num.norm (V.last _)))

structure FilterLaw (D₀ : FullClass M) : Prop where
  full : D₀ (fun _ => True)
  count : ∀ G : M.obj, (∀ i, D₀ (event M (terms M G i))) → D₀ (intersection M G)
  inter : ∀ E E', Region M E → Region M E' → D₀ E → D₀ E' → D₀ (fun x => E x ∧ E' x)
  upward : ∀ E E', Region M E → Region M E' → D₀ E → (∀ x, E x → E' x) → D₀ E'

theorem probability.filter (ad : AD M) (d : probability D₀) : FilterLaw D₀ := by
  obtain ⟨σ,m,h⟩ := d
  constructor
  · exact (h _ (univR M)).mpr (certain fun _ => trivial)
  · intro G a
    apply (h _ (intersectionR M G)).mpr
    apply all_fair (F:=fun i x => event M (terms M G i) (σ x)) ad
    · exact fun i x => (m x).v.mem (termsD (V.const _) i)
    exact fun i => (h _ (eventD _ _)).mp (a i)
  · intro E E' d d' q u
    exact (h _ (fun x => (d x).and (d' x))).mpr (AE.both ((h _ d).mp q) ((h _ d').mp u))
  intro E E' d d' q u
  exact (h _ d').mpr (AE.mono ((h _ d).mp q) fun _ => u _)

def carrier (σ : Real M → Real M) (D₀ : FullClass M) (E : Real M → Prop) :=
  D₀ E ∧ ∀ G, Region M G → D₀ G → law σ (fun x => E x → G x)

theorem carrier_iff (a : carrier σ D₀ E) (d : Region M E) (f : FilterLaw D₀)
    (u : AC D₀ (law σ)) (q : Region M E₁) :
    D₀ E₁ ↔ law σ (fun x => E x → E₁ x) := by
  refine ⟨a.2 _ q,fun t => ?_⟩
  have v : D₀ (fun x => E x → E₁ x) := u _ (fun x => (d x).imp (q x)) t
  have r : Region M (fun x => E x → E₁ x) := fun x => (d x).imp (q x)
  exact f.upward _ _ (fun x => (d x).and (r x)) q (f.inter _ _ d r a.1 v)
    fun _ t => t.2 t.1

end Observation

end Directed
