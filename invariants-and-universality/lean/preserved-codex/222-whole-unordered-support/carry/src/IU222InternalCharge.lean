import IU222BoundedRounding
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


abbrev Charge (M : Model.{u}) := (Real M → Prop) → Fn M

structure Additive (M : Model.{u}) (F : Charge M) : Prop where
  code : ∀ {Γ : Type u} {A : Ctx M Γ} {P : Γ → Real M → Prop} {k : Γ → N M},
    Num A k → D A.up.up.up (fun t => P t.1.1.1 (view M t.2)) →
    Num A (fun t => F (P t) (k t))
  empty : ∀ k, F (fun _ => False) k = 0
  split : ∀ {P Q R : Real M → Prop}, Region M P → Region M Q → Region M R →
    (∀ r, P r → Q r → False) → (∀ r, R r ↔ P r ∨ Q r) →
    SameCost (F R) (addCost (F P) (F Q))

variable {F H : Charge M} {T P : Real M → Prop}

def combine (F H : Charge M) : Charge M := fun P => addCost (F P) (H P)
def multiply (a : N M) (F : Charge M) : Charge M := fun P => timesCost a (F P)
def testCost (T : Real M → Prop) : Charge M := fun P => units (fun r => P r ∧ T r)

theorem combine_ad (f : Additive M F) (h : Additive M H) : Additive M (combine F H) where
  code := fun {_Γ _A P _k} u d => (f.code (P:=P) u d).add (h.code (P:=P) u d)
  empty := fun k => by rw [combine,addCost,f.empty,h.empty,p0]
  split := fun p q r d e => ((f.split p q r d e).add (h.split p q r d e)).trans
    (exact_cost fun _ => add_swap _ _ _ _)

theorem multiply_ad (f : Additive M F) (a : N M) : Additive M (multiply a F) where
  code := fun {_Γ _A P _k} u d => weightedD (Num.const _) (f.code (P:=P) u d)
  empty := fun k => by rw [multiply,timesCost,f.empty,weighted_zero]
  split := fun p q r d e => ((f.split p q r d e).scale a).trans
    (exact_cost fun _ => wt_add _ _ _)

theorem test_ad (ad : AD M) (t : Region M T) : Additive M (testCost T) where
  code := fun {_Γ _A P _k} u d => unitsD (P:=fun g r => P g r ∧ T r) u
    (d.and (t (RV.view (V.last _))))
  empty := (units_null (P:=fun r => False ∧ T r)
    (fun r => (((r.v.eq r.v).neg).congr (fun _ => iff_of_false (fun v => v rfl) id)).and
      (t r))).mp (vacuous_null (fun _ => And.left))
  split := by
    intro P Q R p q r d e
    apply adjacent_cost
    exact units_add ad (fun v => (p v).and (t v)) (fun v => (q v).and (t v))
      (fun v => (r v).and (t v)) (fun s l h => d s l.1 h.1)
      (fun s => by rw [e,or_and_right])

theorem units_ad (ad : AD M) : Additive M (@units M) where
  code := fun {_Γ _A P _k} u d => unitsD (P:=P) u d
  empty := (units_null (P:=fun _ : Real M => False)
    (fun r => ((r.v.eq r.v).neg).congr (fun _ => iff_of_false (fun v => v rfl) id))).mp
    (vacuous_null (fun _ => id))
  split := fun p q r d e => adjacent_cost (units_add ad p q r d e)

theorem charge_compareD (f : Additive M F) (h : Additive M H)
    {P : Γ → Real M → Prop}
    (p : D A.up.up.up.up.up (fun t => P t.1.1.1.1.1 (view M t.2))) :
    D A (fun t => Under (F (P t)) (H (P t))) := by
  let c := (Num.norm (V.last A)).up
  let k := Num.norm (V.last A.up)
  exact D.exN (D.allN ((f.code (P:=fun t => P t.1.1) k p).le
    ((h.code (P:=fun t => P t.1.1) k p).add c)))

end IU222FO.Decode
