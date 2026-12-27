import IU222PredictionTags

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

open IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding

variable {G : M.obj} {x C E r s b : Real M} {n i : N M}

/-- Rows 0,1,... are addressed at even numbers, rows -1,-2,... at odd
numbers. The mask repeats the payload across each nonnegative row. -/
def payload (x : Real M) := tape (fun j => bit (join x (tag 0)) (lo j))

theorem payload_le (x : Real M) : TLe (payload x) x := by
  have q := (join_le (TLe.refl x) (tag_le 0 x)).ap Computes.ident.left
  apply q.cong
  intro j
  rw [payload,q.1.bit_tape,bit_bool]

theorem payload_rows (x : Real M) (j h : N M) :
    bit (payload x) (cp (ev j) h) = bit x j ∧
    bit (payload x) (cp (S (ev j)) h) = 0 := by
  have q := (join_le (TLe.refl x) (tag_le 0 x)).ap Computes.ident.left
  rw [payload,q.1.bit_tape,q.1.bit_tape,lo_cp,lo_cp,bit_bool,bit_bool,ev,
    (join_spec _ _ _).1,(join_spec _ _ _).2,tag_bit,ite_eq_right (lt0 _)]
  exact ⟨rfl,rfl⟩

theorem add_xor (r b : Real M) (i : N M) :
    bx (bit r i) (bit b i) = bit (addBits r b) i := by
  rw [add_bit]
  rcases bit_cases r i with h|h <;> rcases bit_cases b i with v|v <;>
    simp [bx,h,v,nz,Ne.symm nz]

theorem read_difference (r x : Real M) (j h : N M) :
    bx (bit r (cp (ev j) h)) (bit (addBits r (payload x)) (cp (ev j) h)) = bit x j := by
  rw [← add_xor,bxc (bit r _) _,bxc (bit r _) _,bxlaw,bit_bool,(payload_rows x j h).1]

theorem masked_degree (r : Real M) (h : TLe b x) :
    degree (join x r) = degree (join x (addBits r b)) := by
  have u (s) : TLe (join x (addBits s b)) (join x s) :=
    join_le (join_l _ _) ((xor_le s b _ (add_xor s b)).trans
      (join_le (join_r _ _) (h.trans (join_l _ _))))
  exact (degree_eq _ _).mpr ⟨by simpa only [cancel_add] using u (addBits r b),u r⟩

theorem mask_ae (ad : AD M) (E b : Real M) (e : Small E) :
    AE M (fun r => ¬ AllOpen E (addBits r b)) := by
  apply (raw_law ad (fun a => (allOpenD (RV.const _) (addD a (RV.const _))).neg)).mpr
  intro k
  have v : Thin (AllOpen E) k := ⟨E,e k,fun _ h => h k⟩
  exact (translate_thin v b).sub (fun _ => not_not.mp)

theorem masked_edges (ad : AD M) (o : Obstruction x n G C E) (h : TLe b x) :
    AE M (fun r => Edge x E r (addBits r b) ∧ Edge x E r (opposite r)) := by
  have t := outside_small ad o.small
  apply ((t.both (mask_ae ad E b o.small)).both (other_ae t)).imp
  rintro z ⟨⟨a,c⟩,d⟩
  exact ⟨⟨a,c,masked_degree z h⟩,a,d,jcong rfl (other_degree _).symm⟩

def pairOracle (G : M.obj) (n : N M) (r s : Real M) (i t u : N M) :=
  join (record (value G r) i t) (record (value G s) (mate G n r s i) u)

/-- A computation from a degree-matched pair on a payload mask can be
run from the original opposite pair by an internal change of program.
The two records need not be equal and the two masks are distinct. -/
theorem move_computation (o : Obstruction x n G C E) (a : Edge x E r s)
    (l : i < n) (t u c : N M) (h : Recognizes (pairOracle G n r s i t u) x c)
    (v w : N M) :
    ∃ code, Evaluates (bit (pairOracle G n r (opposite r) i v w)) code (bit x) := by
  have k := (tLe_iff_certificates _ _).mpr ⟨c,h⟩
  have e := ((degree_eq _ _).mp (matching o a l).2).2
  have y : TLe x (rep G r i) :=
    k.trans (join_le (join_le (TLe.refl _) (tag_le _ _)) (join_le e (tag_le _ _)))
  exact (degree_order_iff _ _).mp
    (y.trans ((join_l _ _).trans (join_l _ _)))

def MaskFailure (G : M.obj) (x b : Real M) (n : N M) (r : Real M) :=
  ∀ i, i < n → ∀ t u c, ¬Recognizes (pairOracle G n r (addBits r b) i t u) x c

theorem mask_failure (ad : AD M) (o : Obstruction x n G C E) (h : TLe b x) :
    AE M (fun r => Edge x E r (addBits r b) ∧ MaskFailure G x b n r) := by
  apply (masked_edges ad o h).imp
  rintro r ⟨a,z⟩
  refine ⟨a,?_⟩
  intro i l t u c g
  obtain ⟨code,e⟩ := move_computation o a l t u c g 0 0
  obtain ⟨j,q⟩ := matching o z l
  exact o.failure _ _ _ (good_value o.borel z.1) (good_value o.borel z.2.1)
    _ _ l j q 0 0 code e

end IU222FO.Decode
