import Directed.SmallCompact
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

/-- Restrict a null ideal to B, expressed on complementary full sets. -/
def restrictTo (D₀ : FullClass M) (B : Real M → Prop) : FullClass M :=
  fun E => D₀ (fun y => B y → E y)

def tested (D₀ : FullClass M) :=
  ∀ L : Real M → Real M → Prop, BiRegion M L →
    (∀ y, AE (fun t => L t y)) → AE (fun t => D₀ (L t))

theorem restrict_coded (a : classD D₀) (e : Region M E) : classD (restrictTo D₀ E) := by
  intro Γ A v b
  have d : Coded (fun _ => D₀) := fun _ g => a g
  apply evaluation (F:=fun _ => D₀) (Z:=fun z y => E y → event M (v z) y) d
    (RV.const (IU8114.sample 0))
  · intro z Γ' A' x y
    exact (e y).imp (y.v.mem (V.const _))
  let y := RV.view (V.last A.up)
  exact (e y).imp (y.v.mem b.up.up)

theorem restrict_tested (a : tested D₀) (e : Region M E) : tested (restrictTo D₀ E) := by
  intro L d p
  exact a (fun t y => E y → L t y) (fun t y => (e y).imp (d t y))
    fun y => (p y).mono (fun _ h _ => h)

theorem restrict_filter (dc : DC M) (a : FilterLaw D₀) (e : Region M E) :
    FilterLaw (restrictTo D₀ E) := by
  have q (B) (r : Region M B) : Region M (fun y => E y → B y) := fun y => (e y).imp (r y)
  constructor
  · exact a.upward _ _ (univR M) (q _ (univR M)) a.full (fun _ _ _ => trivial)
  · intro G h
    let Z := fun i I => ∀ x, event M I x ↔ (E x → event M (terms M G i) x)
    have r : ObjFamily M Z := by
      intro Γ A _ _ i g
      apply allR
      let y := RV.view (V.last A)
      exact (y.v.mem g.up).iff ((e y).imp (y.v.mem (termsD (V.const _) i.up)))
    have t (i) : ∃ I, M.mem I (events M) ∧ Z i I := by
      obtain ⟨I,v,j⟩ := normalized (E:=fun y => E y → event M (terms M G i) y) (q _ (eventD M (terms M G i)))
      exact ⟨I,v,fun x => by rw [j]⟩
    obtain ⟨H,b⟩ := select_objects dc r t
    have w (i) : D₀ (event M (terms M H i)) := by
      rw [show event M (terms M H i) = (fun y => E y → event M (terms M G i) y) from
        funext fun y => propext ((b i).2 y)]
      exact h i
    exact a.upward _ _ (intersectionR _ _) (q _ (intersectionR _ _)) (a.count H w)
      (fun x f s i => ((b i).2 x).mp (f i) s)
  · intro B C b c h l
    exact a.upward _ _ (fun y => (q _ b y).and (q _ c y)) (q (fun y => B y ∧ C y) (fun y => (b y).and (c y)))
      (a.inter _ _ (q _ b) (q _ c) h l) (fun _ z p => ⟨z.1 p,z.2 p⟩)
  intro B C b c h l
  exact a.upward _ _ (q _ b) (q _ c) h (fun y z p => l y (z p))

theorem restrict_proper (h : ¬D₀ (fun y => ¬E y)) :
    ¬restrictTo D₀ E (fun _ => False) := h

end Observation

end Directed
