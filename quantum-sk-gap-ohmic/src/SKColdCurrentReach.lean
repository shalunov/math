module
public import SKColdCurrentSwitch

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace SKCold.Current

variable {E V : Type} [Fintype E]

def crosses (s : Finset V) (x y : V) : Prop :=
  (x ∈ s ∧ y ∉ s) ∨ (y ∈ s ∧ x ∉ s)

theorem cut_site (s : Finset V) (x : V) :
    (∑ q ∈ s, siteParity x q) = (if x ∈ s then 1 else 0) := by
  simp [siteParity,Finset.sum_ite_eq']

theorem cut_endpoints (s : Finset V) (x y : V) :
    (∑ q ∈ s, endpointParity x y q) = if crosses s x y then 1 else 0 := by
  simp only [endpointParity,Pi.add_apply,Finset.sum_add_distrib,cut_site]
  by_cases hx : x∈s <;> by_cases hy : y∈s <;> simp [crosses,hx,hy,addSelf]

/-- Exact mod-two discrete divergence theorem. It counts edge labels, not
endpoint pairs, so parallel quotient edges and reversal need no special case. -/
theorem parity_cut (s : Finset V) (src dst : E → V) (c : E → Parity) :
    (∑ q ∈ s, parity src dst c q) =
      ∑ e : E, if crosses s (src e) (dst e) then c e else 0 := by
  change (∑ q ∈ s, ∑ e : E, c e * endpointParity (src e) (dst e) q) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [←Finset.mul_sum,cut_endpoints]
  split <;> simp [*]

/-- At least one positive downstairs current edge must leave the reached set.
In a terminal cover exploration every crossing label has been tested closed;
this lemma supplies the source-sector contradiction if b were still unreached. -/
theorem positive_source_exit (s : Finset V) (src dst : E → V) (n : E → ℕ)
    {a b : V} (ha : a∈s) (hb : b∉s)
    (hsource : parity src dst (fun e => (n e : Parity)) = endpointParity a b) :
    ∃ e : E, crosses s (src e) (dst e) ∧ 0 < n e := by
  by_contra h
  have h0 : (∑ e : E, if crosses s (src e) (dst e) then (n e : Parity) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : crosses s (src e) (dst e)
    · have hn : n e=0 := Nat.eq_zero_of_not_pos (fun hp => h ⟨e,he,hp⟩)
      simp [he,hn]
    · simp [he]
  have hs := parity_cut s src dst (fun e => (n e : Parity))
  have hcross : crosses s a b := Or.inl ⟨ha,hb⟩
  rw [hsource,cut_endpoints,if_pos hcross,h0] at hs
  exact one_ne_zero hs

/-- An exploration that has tested every final outgoing edge closed in the
combined multiplicity cannot leave the downstairs target unvisited. -/
theorem all_closed_reaches (s : Finset V) (src dst : E → V) (m n : E → ℕ)
    {a b : V} (ha : a∈s)
    (hsource : parity src dst (fun e => (n e : Parity)) = endpointParity a b)
    (hclosed : ∀ e, crosses s (src e) (dst e) → m e+n e=0) : b∈s := by
  by_contra hb
  obtain ⟨e,he,hp⟩ := positive_source_exit s src dst n ha hb hsource
  have hz := hclosed e he
  omega

/-- The arbitrary currents on unpaired edges can contribute independent parity
offsets upstairs and downstairs. They remain exactly unchanged on switching. -/
def fixed_offsets_source_equiv {W : Type} {src dst : E → V} (π : V → W)
    {a z : V} (p : CopyWalk src dst a z)
    (A U : V → Parity) (B D : W → Parity) :
    {c : E → Parity // U + parity src dst c = A ∧
      D + parity (π ∘ src) (π ∘ dst) (complement c) = B} ≃
    {c : E → Parity // U + parity src dst c = A+endpointParity a z ∧
      D + parity (π ∘ src) (π ∘ dst) (complement c) =
        B+endpointParity (π a) (π z)} := by
  refine {
    toFun := fun c => ⟨c.val+p.mask, ?_⟩
    invFun := fun c => ⟨c.val+p.mask, ?_⟩
    left_inv := fun c => Subtype.ext (addTwice c.val p.mask)
    right_inv := fun c => Subtype.ext (addTwice c.val p.mask) }
  · obtain ⟨hu,hd⟩ := recolor_switches_both π p c.val
    exact ⟨by rw [hu,←add_assoc,c.property.1], by rw [hd,←add_assoc,c.property.2]⟩
  · obtain ⟨hu,hd⟩ := recolor_switches_both π p c.val
    exact ⟨by rw [hu,←add_assoc,c.property.1,addTwice],
      by rw [hd,←add_assoc,c.property.2,addTwice]⟩

end SKCold.Current
end

#print axioms SKCold.Current.parity_cut
#print axioms SKCold.Current.positive_source_exit
#print axioms SKCold.Current.all_closed_reaches
#print axioms SKCold.Current.fixed_offsets_source_equiv
