import IU1636Realize

/-! Finite tuple addresses and the exclusion in an arbitrary named
ambient semigroup. Only the associative law of the host is used. -/
noncomputable section
namespace IU.Model1636.Hosts.Semi
open Steps Cardinal IU1632 IU1645 IU.Root.Ch17.JointGroups Boundary
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A} {H : Semi A}

abbrev Addresses := V → Fin 9 → V
def row (d : Addresses) (i : V) (j : Fin 9) : Point A :=
  TG.point (Equiv.refl V) (d i j)

theorem address_book : ∃ d : Addresses, Function.Surjective d := by
  let : Nonempty V := Cardinal.mk_ne_zero_iff.mp
    ((mk_ord_toType lam).trans_ne (ne_of_gt (aleph0_pos.trans uncountable_lam)))
  exact IU1635.list_of_bound (interval_finite_tuple_card regular_lam.1 (mk_ord_toType lam).le 9)

theorem address {d : Addresses} (hd : Function.Surjective d) (x : Fin 9 → Point A) :
    ∃ a : Point A, ∀ i j, a.piece i ≤ (x j).agree (row d i j) := by
  let : Nonempty V := Cardinal.mk_ne_zero_iff.mp
    ((mk_ord_toType lam).trans_ne (ne_of_gt (aleph0_pos.trans uncountable_lam)))
  let b (i : V) := ⨅ j, (x j).agree (row d i j)
  have h : (⊤ : A) ≤ ⨆ i, b i := by
    refine TG.casesTuple (Equiv.refl V) ⊤ x fun q _ y hy => ?_
    obtain ⟨i,rfl⟩ := hd y
    exact le_iSup_of_le i (le_iInf hy)
  obtain ⟨a,ha⟩ := Index.select b h
  exact ⟨a,fun i j => (top_inf_eq _).ge.trans ((ha i).trans (iInf_le _ j))⟩

def typed (H : Semi A) (x : Fin 9 → Point A) : A := ⨅ j, H.carrier (x j)
def phi (H : Semi A) (b : Bool) (x y : Fin 9 → Point A) : A :=
  H.typed x ⊓ H.typed y ⊓
    if b then (H.mul (y 2) (x 7)).agree (y 3) ⊓
      (H.mul (x 6) (y 4)).agree (H.mul (x 7) (y 4)) ⊓
      (H.mul (x 7) (y 4)).agree (H.mul (y 5) (x 8))
    else (H.mul (x 0) (y 6)).agree (x 1)

def psi (H : Semi A) (x y z : Fin 9 → Point A) : A :=
  (H.mul (x 0) (z 5)).agree (H.mul (y 2) (z 5)) ⊓
  ((H.mul (x 1) (z 4)).agree (H.mul (y 3) (z 4)))ᶜ

def diagram (H : Semi A) (d : Addresses) : Diagram A where
  edge b i j := H.phi b (row d i) (row d j)
  triple i j k := H.psi (row d i) (row d j) (row d k)

theorem exclude (h : H.Laws p) (d : Addresses) : (H.diagram d).Excludes p := by
  intro q hq i j k l h₀ h₁ h₂ h₃
  let a := row (A := A) d i
  let b := row (A := A) d j
  let c := row (A := A) d k
  let t := row (A := A) d l
  have ha (n : Fin 9) : H.has q (a n) := h₀.trans (inf_le_left.trans (inf_le_left.trans (iInf_le _ n)))
  have hb (n : Fin 9) : H.has q (b n) := h₀.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ n)))
  have hc (n : Fin 9) : H.has q (c n) := h₁.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ n)))
  have ht (n : Fin 9) : H.has q (t n) := h₂.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ n)))
  simp only [diagram,phi,psi,Bool.false_eq_true,ite_false,ite_true,le_inf_iff] at h₀ h₁ h₂ h₃
  have step1 := h.mul_congr q hq _ _ _ _ (ha 1) (ht 4) (rev h₀.2) (refl _ _)
  have step2 := h.assoc q hq _ _ _ (ha 0) (hb 6) (ht 4)
  have step3 := h.mul_congr q hq _ _ _ _ (ha 0) (h.mul_mem q hq _ _ (hb 6) (ht 4))
    (refl _ _) (Test.trans h₂.2.1.2 h₂.2.2)
  have step4 := rev (h.assoc q hq _ _ _ (ha 0) (ht 5) (hb 8))
  have step5 := h.mul_congr q hq _ _ _ _ (h.mul_mem q hq _ _ (ha 0) (ht 5)) (hb 8) h₃.1 (refl _ _)
  have step6 := h.assoc q hq _ _ _ (hc 2) (ht 5) (hb 8)
  have step7 := h.mul_congr q hq _ _ _ _ (hc 2) (h.mul_mem q hq _ _ (ht 5) (hb 8))
    (refl _ _) (rev h₂.2.2)
  have step8 := rev (h.assoc q hq _ _ _ (hc 2) (hb 7) (ht 4))
  have step9 := h.mul_congr q hq _ _ _ _ (h.mul_mem q hq _ _ (hc 2) (hb 7)) (ht 4)
    h₁.2.1.1 (refl _ _)
  have he := Test.trans step1 (Test.trans step2 (Test.trans step3 (Test.trans step4
    (Test.trans step5 (Test.trans step6 (Test.trans step7 (Test.trans step8 step9)))))))
  exact (le_inf he h₃.2).trans_eq inf_compl_eq_bot

namespace Bank
variable {X : Type} [SemigroupWithZero X] {C : Bank A X} {f : Point A → Point A}
variable {x y : Ultra A → X} {a b : Point A} {r : A}

structure Image (C : Bank A X) (f : Point A → Point A) (q : A)
    (x : Ultra A → X) (a : Point A) : Prop where
  covered : C.covered x
  valid : q ≤ (f (C.encode x)).agree a

theorem Image.has (h : Image C f q x a) (hh : H.Laws p) (hf : C.object.Embeds H r f)
    (hp : q ≤ p) (hr : q ≤ r) : H.has q a :=
  hh.ext q hp _ _ (hf.mem q hr _ (C.mem h.covered)) h.valid

theorem Image.prod (h : Image C f q x a) (g : Image C f q y b)
    (hh : H.Laws p) (hf : C.object.Embeds H r f) (hp : q ≤ p) (hr : q ≤ r) :
    Image C f q (x*y) (H.mul a b) := by
  have hx := C.mem (q := q) h.covered
  have hy := C.mem (q := q) g.covered
  exact ⟨C.closed h.covered g.covered,Test.trans (rev ((hf.inj _ hr _ _
    ((C.laws r).mul_mem _ hr _ _ hx hy) (C.mem (C.closed h.covered g.covered))).mp
      (C.mul_correct h.covered g.covered))) (Test.trans (hf.mul _ hr _ _ hx hy)
        (hh.mul_congr q hp _ _ _ _ (hf.mem q hr _ hx) (hf.mem q hr _ hy) h.valid g.valid))⟩

theorem Image.eq (h : Image C f q x a) (g : Image C f q y b)
    (hf : C.object.Embeds H r f) (hr : q ≤ r) (read : ∀ b, C.v.run {U | U.holds b} = b)
    (e : ∀ U : Ultra A, U.holds q → x U = y U) : q ≤ a.agree b :=
  Test.trans (rev h.valid) (Test.trans ((hf.inj _ hr _ _ (C.mem h.covered) (C.mem g.covered)).mp
    ((C.equal h.covered g.covered).mpr ((read q).ge.trans (C.v.mono e)))) g.valid)

theorem Image.ne (h : Image C f q x a) (g : Image C f q y b)
    (hf : C.object.Embeds H r f) (hr : q ≤ r) (read : ∀ b, C.v.run {U | U.holds b} = b)
    (e : ∀ U : Ultra A, U.holds q → x U ≠ y U) : q ≤ (a.agree b)ᶜ := by
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have hx := C.mem (q := q ⊓ a.agree b) h.covered
  have hy := C.mem (q := q ⊓ a.agree b) g.covered
  have he := (C.equal h.covered g.covered).mp ((hf.inj _ (inf_le_left.trans hr) _ _ hx hy).mpr
    (Test.trans (inf_le_left.trans h.valid) (Test.trans inf_le_right (rev (inf_le_left.trans g.valid)))))
  have hn : q ≤ (C.v.eqv x y)ᶜ := by
    rw [Eval.eqv,C.v.neg]
    exact (read q).ge.trans (C.v.mono e)
  exact (le_inf he (inf_le_left.trans hn)).trans_eq inf_compl_eq_bot

end Bank
end IU.Model1636.Hosts.Semi
