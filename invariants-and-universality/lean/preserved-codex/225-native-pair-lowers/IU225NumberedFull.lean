import IU225AEToFull
import SingleTape224

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU225.AEToFull
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

/-- Use the exact old singleton thin-cover producer on the same tape.
The receiver itself does not require AD or an external measurability axiom. -/
theorem singleton_typical_to_full (j : M.obj) {P : Real M → Prop}
    (h : IU222FO.Typical M (IU222FO.single M j) (fun r => P (IU222FO.row M r j))) :
    IU225.Full P :=
  ae_to_full (Joined224.ofThin (Joined224.singletonThin j h))

/-- Before the numeric cover conversion, use the published section law
on the very same numbered chart and its own internal completed nullity. -/
theorem numbered_typical_to_full (ad : AD M) {I e : M.obj} (h : Numbered M I e)
    {P : M.obj → Prop} (d : Region M (fun t => P (IU221FO.sample I e t)))
    (typ : IU222FO.Typical M I P) : IU225.Full (fun t => P (IU221FO.sample I e t)) := by
  apply ae_to_full
  apply Joined224.ofThin
  exact (IU222FO.Dyadic.sample_null ad h (P := fun r => ¬P r)
    (fun u => (d u).neg)).mp typ

/-- The nominal row supplied by the product chart is definitionally
the same free tape as the numerical cp-stripe once its address is known. -/
theorem sampled_native_row {I e j : M.obj} (h : M.mem j I) {i : N M}
    (eq : serial M e j = i) (x : Real M) :
    IU222FO.row M (IU221FO.sample I e x) j = IU225.row x i := by
  apply Real.by_bit
  intro t
  rw [sample_bit h,eq]
  unfold bit
  rw [IU225.row_spec]

/-- Use the original internally coded domain of position numerals;
no ambient enumeration or reshuffling of the user's rows. -/
def nativeSites (A : IU225.ListCode M) := IU225.collect M A.Pos

theorem native_sites_spec (A : IU225.ListCode M) (i : M.obj) :
    M.mem i (nativeSites A) ↔ M.mem i M.omega ∧ A.Pos (asN M i) := by
  have d : D (base M) (fun i => A.Pos (asN M i)) := by
    unfold IU225.ListCode.Pos IU225.Has IU225.ListCode.len; fd
  obtain ⟨b,h⟩ := sep M.omega d
  unfold nativeSites IU225.collect
  rw [pick_spec (p := fun s => ∀ x, M.mem x s ↔ M.mem x M.omega ∧ A.Pos (asN M x)) h
    (fun z hz => M.ext z b fun x => (hz x).trans (h x).symm)]
  exact h i

theorem native_site_mem (A : IU225.ListCode M) (i : N M) (hi : A.Pos i) :
    M.mem i.v (nativeSites A) :=
  (native_sites_spec A i.v).mpr ⟨i.ok,by simpa only [asN_v] using hi⟩

def nativeNumbering (A : IU225.ListCode M) :=
  IU222FO.array M (nativeSites A) (fun x => x)

theorem native_numbered (A : IU225.ListCode M) :
    Numbered M (nativeSites A) (nativeNumbering A) := by
  have a := IU222FO.array_spec (I := nativeSites A) (V.root M)
  constructor
  · intro x hx
    unfold nativeNumbering
    rw [IU222FO.array_read a hx]
    exact ((native_sites_spec _ _).mp hx).1
  · intro x y hx hy h
    unfold nativeNumbering at h
    rwa [IU222FO.array_read a hx,IU222FO.array_read a hy] at h

theorem native_serial (A : IU225.ListCode M) (i : N M) (hi : A.Pos i) :
    serial M (nativeNumbering A) i.v = i := by
  unfold serial nativeNumbering
  rw [IU222FO.array_read (IU222FO.array_spec (V.root M)) (native_site_mem A i hi),asN_v]

/-- Transport the genuine two-site product event to the native IU225
full tape. The kernel verifies both actual rows of the same draw. -/
theorem native_two_rows (A : IU225.ListCode M) (ad : AD M) {j k : N M}
    (hj : A.Pos j) (hk : A.Pos k) {P : Real M → Real M → Prop}
    (d : Region M (fun r => P (IU225.row r j) (IU225.row r k)))
    (typ : IU222FO.Typical M (nativeSites A)
      (fun r => P (IU222FO.row M r j.v) (IU222FO.row M r k.v))) :
    IU225.Full (fun r => P (IU225.row r j) (IU225.row r k)) := by
  have eq : (fun r => P
      (IU222FO.row M (IU221FO.sample (nativeSites A) (nativeNumbering A) r) j.v)
      (IU222FO.row M (IU221FO.sample (nativeSites A) (nativeNumbering A) r) k.v)) =
      fun r => P (IU225.row r j) (IU225.row r k) := by
    funext r
    rw [sampled_native_row (native_site_mem A j hj) (native_serial A j hj),
        sampled_native_row (native_site_mem A k hk) (native_serial A k hk)]
  rw [← eq]
  exact numbered_typical_to_full ad (native_numbered A) (eq.symm ▸ d) typ

end IU225.AEToFull
