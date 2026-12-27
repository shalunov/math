import IU225NumberedFull
import Consequences224

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU225.AEToFull
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

/-- The base-row array uses precisely the bases of the same native
numbered ListCode, including repeated base degrees. -/
def nativeBases (A : IU225.ListCode M) :=
  IU222FO.rowsOf M (nativeSites A) (fun i => A.baseAt (lo (asN M i)))

theorem native_base_read (A : IU225.ListCode M) (j : N M) (hj : A.Pos j) :
    IU222FO.row M (nativeBases A) j.v = A.baseAt (lo j) := by
  have d : RV (base M) (fun i => A.baseAt (lo (asN M i))) := by
    unfold IU225.ListCode.baseAt
    exact RV.view ((V.const A.bases).rd ((Num.norm (V.root M)).lo.v))
  unfold nativeBases
  rw [IU222FO.row_rowsOf d (native_site_mem A j hj),asN_v]

/-- Whole-row relative nullity in the actual IU225 law is a receiver
for the published §224 cone theorem, not a second density or cone proof. -/
theorem fixed_lower_avoid_full (ad : AD M) (x b : Real M) (h : ¬TLe x b) :
    IU225.Full (fun r => ¬TLe x (join b r)) := by
  apply ae_to_full
  apply Classical.byContradiction
  intro h'
  exact h ((Joined224.positive_cone ad x b).mp h')

/-- The exact native two-draw consequence: the sampled degrees differ,
and any joint lower bound already lies below both original base rows. -/
theorem native_pair_lowers (A : IU225.ListCode M) (ad : AD M) {j k : N M}
    (hj : A.Pos j) (hk : A.Pos k) (hne : j ≠ k) :
    IU225.Full (fun t =>
      IU225.sample A t j ≠ IU225.sample A t k ∧
      ∀ x : Real M, TLe x (join (A.baseAt (lo j)) (IU225.row t j)) →
        TLe x (join (A.baseAt (lo k)) (IU225.row t k)) →
        TLe x (A.baseAt (lo j)) ∧ TLe x (A.baseAt (lo k))) := by
  let P : Real M → Real M → Prop := fun u v =>
    degree (join (A.baseAt (lo j)) u) ≠ degree (join (A.baseAt (lo k)) v) ∧
    ∀ x : Real M, TLe x (join (A.baseAt (lo j)) u) →
      TLe x (join (A.baseAt (lo k)) v) →
      TLe x (A.baseAt (lo j)) ∧ TLe x (A.baseAt (lo k))
  have d : Region M (fun t => P (IU225.row t j) (IU225.row t k)) := by
    intro Γ C t r
    unfold P
    have a := (RV.const (A.baseAt (lo j))).join (IU225.rowV r (Num.const j))
    have b := (RV.const (A.baseAt (lo k))).join (IU225.rowV r (Num.const k))
    refine (((V.degree a).eq (V.degree b)).neg).and ?_
    apply D.allR
    let u := RV.view (V.last C)
    exact (D.TLe u a.up).imp ((D.TLe u b.up).imp
      ((D.TLe u (RV.const _)).and (D.TLe u (RV.const _))))
  change IU225.Full (fun t => P (IU225.row t j) (IU225.row t k))
  apply native_two_rows A ad hj hk d
  have cnt : IU222FO.CountableIn M (nativeSites A) :=
    ⟨nativeNumbering A,native_numbered A⟩
  have q := Joined224.independent_lowers ad cnt (nativeBases A)
    (native_site_mem A j hj) (native_site_mem A k hk) (fun e => hne (N.ext e))
  unfold IU222FO.X at q
  simpa only [P,native_base_read A j hj,native_base_read A k hk] using q

end IU225.AEToFull
