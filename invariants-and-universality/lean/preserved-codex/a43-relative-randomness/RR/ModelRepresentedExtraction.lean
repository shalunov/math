import RR.ModelGridTail
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

open Rounding OpenMass

/-- A numerical obstruction at every sufficiently fine common refinement.
The recovered point, its two reductions, and its strict increase over the
base are obtained before any row data are supplied. -/
def Residual (b W U : Real M) (f : Fn M) (k : N M) :=
  ∀ (l : Fn M) (V : N M → Real M) (p : Op M),
    Computes (Null M) l →
    (∀ n e, e < l n → ∀ x, Coordinates (draw W e x)) →
    (∀ n j e, e < l n → ∀ x, OpenAt (V n) (cp j e) x →
      ∃ i a, UnderBump (record f) (draw W e x) j i a) →
    Rows (Listing.run p (record f)) (fun n => law b (V n)) →
    ∃ n H, S (S k) ≤ n ∧ ∀ h, H ≤ h →
      BrokenGrid (law b U) (reader M) f l V (S (S k)) n h

theorem represented_failure (ad : AD M) {b W U R D E : Real M} {g : Real M → Real M}
    (cat : Catalog W U) (d : Small D)
    (v : ∀ x, ¬AllOpen D x → Names (law b U) (reader M) x)
    (z : Field (fun x => (g x).v))
    (e : ∀ x, ¬AllOpen E x → ¬AllOpen D x)
    (t : ∀ x, ¬AllOpen E x → TLe (name (law b U) (reader M) x) (g x) ∧
      ¬TLe (g x) (name (law b U) (reader M) x))
    (s : Positive (fun x => ¬AllOpen E x ∧ Recovers g R x))
    (bad : ¬∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (name (law b U) (reader M) x) r) :
    Below (law b U) R ∧ ¬Below R (law b U) ∧
    ∃ f : Fn M, Brackets f ∧ Cube f ∧ Coordinates (record f) ∧
      Below (record f) R ∧ Below R (record f) ∧ Below (law b U) (record f) ∧
      ¬Below (record f) (law b U) ∧
      ∀ k, ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k → Residual b W U f k := by
  obtain ⟨low,high⟩ := strict_record ad v e t s
  obtain ⟨f,y,c,c₀,z₀,r⟩ := continuous_record ad z s
  refine ⟨low,high,f,y,c,c₀,z₀,r,OpenMass.through low r,fun a =>
    high (OpenMass.through r a),?_⟩
  intro k w l V p j m a o
  obtain ⟨p₀,L,T,δ,σ,v₀⟩ := rounded_bumps y c z₀ r (self_below _) high j
    (precision_inside M) cat m a o
  exact counts_tail v d e (fun x l => (t x l).1) w bad y.inside δ σ v₀

theorem represented_extraction (ad : AD M) (b W : Real M) :
    ∃ U, Catalog W U ∧
    let B := law b U
    let q := reader M
    let a := name B q
    ∃ D, Field (fun x => (a x).v) ∧ Small D ∧
      (∀ x, ¬AllOpen D x → TLe b (a x) ∧ TLe x (a x)) ∧
      (∀ x y, ¬AllOpen D x → ¬AllOpen D y → degree x = degree y → degree (a x) = degree (a y)) ∧
      ∀ (g : Real M → Real M) (E R : Real M), Field (fun x => (g x).v) → Small E →
        (∀ x, ¬AllOpen E x → ¬AllOpen D x) →
        (∀ x, ¬AllOpen E x → TLe (a x) (g x) ∧ ¬TLe (g x) (a x)) →
        Positive (fun x => ¬AllOpen E x ∧ Recovers g R x) →
        (∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (a x) r) ∨
        (Below B R ∧ ¬Below R B ∧
        ∃ f : Fn M, Brackets f ∧ Cube f ∧ Coordinates (record f) ∧
          Below (record f) R ∧ Below R (record f) ∧ Below B (record f) ∧ ¬Below (record f) B ∧
          ∀ k, ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k → Residual b W U f k) := by
  obtain ⟨U,cat⟩ := catalog W
  obtain ⟨D,d,v⟩ := law_names b U
  have h := name_domain (base_below b U) v
  exact ⟨U,cat,D,name_field _ _,d,h.1,h.2,fun _ _ _ z _ e t s =>
    Classical.or_iff_not_imp_left.mpr (represented_failure ad cat d v z e t s)⟩

end RR.Internal.Representation
