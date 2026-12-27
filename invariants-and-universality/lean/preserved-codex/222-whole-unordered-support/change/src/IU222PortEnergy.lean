import IU222PortSpectrum
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Expansion
open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 14000000
variable {m l a b : N M} {s t : Real M} {P Q : Real M → Prop}
    {F C : Real M → Z M} {G : N M → Real M → Z M}


def forward (m : N M) (C : Real M → Z M) (a : N M) (s : Real M) :=
  oneAt (¬Returns m s a) (C s)
def returning (m : N M) (C : Real M → Z M) (a : N M) (s : Real M) :=
  oneAt (Returns m s a) (C s)
def wave (m : N M) (G : N M → Real M → Z M) (a : N M) :=
  synth m (shifts a) (G a)

theorem forwardD (m : N M) (d : ZR C) : Family (forward m C) :=
  fun _ _ _ _ p q => oneD (returnsD m q p).neg (d q)
theorem returningD (m : N M) (d : ZR C) : Family (returning m C) :=
  fun _ _ _ _ p q => oneD (returnsD m q p) (d q)
theorem waveD (m : N M) (d : Family G) : Family (wave m G) := by
  intro Γ A j r u v
  apply massD (F:=fun t s => G (j t) s * chi m s (shifts (j t) (r t)))
  let b := sampleD m (Num.norm (V.last A))
  exact (d u.up b).mul (chiD (Num.const _) b (shiftsD u.up v.up))

theorem flat_pair (e : Flat m C) (a : N M) :
    Flat m (forward m C a) ∧ Flat m (returning m C a) := by
  have h (s t : Real M) (w : Agree s t m) : Returns m s a = Returns m t a :=
    propext ⟨returns_move w a,returns_move (fun i l => (w i l).symm) a⟩
  constructor
  · intro s t w; unfold forward; rw [h s t w,e s t w]
  intro s t w; unfold returning; rw [h s t w,e s t w]

theorem forward_bound (m a : N M) (d : ZR C) : energy m (forward m C a) ≤ energy m C := by
  have g := (forwardD m d).atNat a
  apply massLe m (g.mul g) (d.mul d)
  intro s
  by_cases h : Returns m s a
  · unfold forward; rw [one_no (not_not.mpr h)]
    have := IU863.Labels.Walsh.square (C s); grind
  unfold forward; rw [one_yes h]; grind

theorem returning_sum (m n : N M) (d : ZR C) :
    sum n (fun a => energy m (returning m C a)) ≤ energy m C := by
  have e := returningD m d
  have f := e.mul e
  unfold energy
  rw [← switch f n m]
  apply massLe m (f.sum n) (d.mul d)
  intro s
  unfold IU863.Labels.Walsh.total
  have u := f.atReal s
  by_cases h : ∃ a, a < n ∧ Returns m s a
  · obtain ⟨a,w,t⟩ := h
    rw [sumSingle u w (by
      intro j _ v
      unfold returning
      rw [one_no (fun q => v (unique_return q t))]
      grind)]
    unfold returning; rw [one_yes t]; grind
  rw [sumEq u (ziC 0) (n:=n) (by
    intro a l
    unfold returning
    rw [one_no (fun q => h ⟨a,l,q⟩)]
    grind),sumC]
  have := IU863.Labels.Walsh.square (C s); grind

end Expansion
end IU222FO.Decode
