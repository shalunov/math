import IU225FiniteCertComplete

open IU16410 IU823FO IU823FO.Machine Classical
open IU225.FiniteCert IU225.PackedProgram

noncomputable section
namespace IU222FO.CertifiedRecoding

universe u
variable {M : Model.{u}}

set_option maxHeartbeats 14000000
set_option maxRecDepth 4500

/-- Recognize the selected output by finite derivation tables, not by
requiring that all registers of this particular code have a total run. -/
def Recognizes (r s : Real M) (c : N M) : Prop :=
  ∀ i, ∃ w, Checks (bit r) c i (bit s i) w

/-- A full run yields finite certificates on every input. Conversely,
searching the decidable certificate relation computes the accepted real.
The program that performs the search need not be the given code. -/
theorem tLe_iff_certificates (r s : Real M) :
    TLe s r ↔ ∃ c, Recognizes r s c := by
  constructor
  · intro h
    obtain ⟨_,n,k,P,F,_,hk,hp,he,hx⟩ := (degree_order_iff s r).mp h
    refine ⟨cp n (cp k (IU863.pack M P n)),fun i => ?_⟩
    exact result_has_certificate (bitIn r) ⟨n,k,P,F,rfl,hk,hp,he,congrFun hx i⟩
  · rintro ⟨c,h⟩
    let o := bit r
    let p : N M → Prop := fun z => Checks o c (lo z) (lo (hi z)) (hi (hi z))
    have test : Tests o p := tests_checks (bitIn r) (.kon c)
      Computes.ident.left Computes.ident.right.left Computes.ident.right.right
    let q : N M → N M := fun i => pick 0 (Smallest (fun z => p (cp i z)))
    have smallest (i : N M) : Smallest (fun z => p (cp i z)) (q i) := by
      obtain ⟨w,hw⟩ := h i
      obtain ⟨v,hv⟩ := Machine.least (P := fun z => p (cp i z))
        (tests_definable test ((Num.const i).cp (Num.norm (V.root M))))
        ⟨cp (bit s i) w,by simpa only [p,o,lo_cp,hi_cp] using hw⟩
      have e : q i = v := pick_spec hv (fun _ z => z.eq hv)
      exact e.symm ▸ hv
    have search : Computes o q := Computes.search test (by
      intro i
      refine ⟨ite_eq_left (smallest i).1,fun j hj => ?_⟩
      rw [ite_eq_right ((smallest i).2 j hj)]
      exact nz)
    apply search.left.cong
    intro i
    obtain ⟨w,hw⟩ := h i
    have cq : Checks o c i (lo (q i)) (hi (q i)) := by
      simpa only [p,lo_cp,hi_cp] using (smallest i).1
    exact checks_unique cq hw

theorem recognizes_unique {r s t : Real M} {c : N M}
    (hs : Recognizes r s c) (ht : Recognizes r t c) : s = t := by
  apply Real.by_bit
  intro i
  obtain ⟨w,hw⟩ := hs i
  obtain ⟨v,hv⟩ := ht i
  exact checks_unique hw hv

/-- A genuinely finite front already decides this specific indexed
certificate with one queried digit of the target, even when both full
executions of the original program fail. -/
theorem check_of_prefix {r r' s s' : Real M} {c i w : N M}
    (hr : ∀ j, j < lo w → bit r j = bit r' j) (hs : bit s i = bit s' i) :
    Checks (bit r) c i (bit s i) w ↔ Checks (bit r') c i (bit s' i) w := by
  rw [← hs]
  exact ⟨checks_prefix hr,checks_prefix (fun j hj => (hr j hj).symm)⟩

end IU222FO.CertifiedRecoding
