import IU1636NilTests

/-! Reassemble the actual §15.6 Node construction over the ultrafilters.
At a trivial fibre only zero is retained. The palette uses the closure
of the checked constructors, never the set of all moving names. -/
noncomputable section
namespace IU.Model1636.Hosts.Semi.Nodes
open Steps Cardinal IU1632 IU1645 IU.Root.Ch17.JointGroups.Boundary SemigroupTests
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {E : Theory A}
abbrev Table (A : Type) [CompleteBooleanAlgebra A] := Ultra A → V → V → V
abbrev Key := V ⊕ Label lam
def z : V := (Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType lam).trans_ne (ne_of_gt (aleph0_pos.trans uncountable_lam)))).some
abbrev Space (E : Theory A) (D : Table A) := ∀ U, Node (shortTheory E U) z (D U)
def constructorAt (E : Theory A) (D : Table A) : Key → Space E D
  | .inl i => fun _ => .ann i
  | .inr j => fun _ => .gen j

variable {D : Table A}
def mask (x : Space E D) (U W : Ultra A) : Node (shortTheory E W) z (D W) :=
  if W = U ∧ ¬TrivialLaw.{0} (shortTheory E W) then x W else 0

structure Host (E : Theory A) (D : Table A) where
  C : Bank A (Space E D)
  read : ∀ b, C.v.run {U | U.holds b} = b
  model : C.object.Models ⊤ E (C.encode 0)
  pure : ∀ k, C.covered (mask (constructorAt E D k))

theorem make (E : Theory A) (D : Table A) : Nonempty (Host E D) := by
  have h₁ := (mk_ord_toType lam).le
  have h₂ : #Key ≤ lam := by
    rw [Key,mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_add h₁ (IU1635.prod_bound regular_lam.1 h₁
      (IU1635.prod_bound regular_lam.1 h₁ h₁))).trans_eq (Cardinal.add_eq_self regular_lam.1)
  have hsize : #(insert 0 (Set.range (constructorAt E D)) : Set (Space E D)) ≤ lam :=
    mk_insert_le.trans ((add_le_add (mk_range_le.trans h₂)
      (one_le_aleph0.trans regular_lam.1)).trans_eq (Cardinal.add_eq_self regular_lam.1))
  obtain ⟨R,hr,hm,hR⟩ := generated_binary_card (· * ·) regular_lam.1 hsize
  have hz := hr (Set.mem_insert 0 _)
  let : Nonempty ↥R := ⟨⟨_,hz⟩⟩
  obtain ⟨g,hg⟩ := IU1635.list_of_bound hR
  obtain ⟨e,he⟩ := Eval.stone A
  let c : Palette A (Ultra A) (Space E D) lam := {
    v := e
    pt := id
    read := he
    rep := fun i => mask (g i).val
    base := z }
  have rep {x : Space E D} (hx : x ∈ R) : ∃ i, mask x = c.rep i := by
    obtain ⟨i,hi⟩ := hg ⟨x,hx⟩
    exact ⟨i,congrArg mask (congrArg Subtype.val hi.symm)⟩
  have hc : c.covered 0 := by
    obtain ⟨i,hi⟩ := rep hz
    have h0 : mask (0 : Space E D) = 0 := by
      funext U W
      unfold mask
      split <;> rfl
    rw [← h0,hi]
    exact c.hasRep _
  have hmul (i j : V) : ∃ k, c.rep i * c.rep j = c.rep k := by
    obtain ⟨k,hk⟩ := rep (hm _ (g i).property _ (g j).property)
    refine ⟨k,?_⟩
    rw [← hk]
    funext U W
    change mask (g i).val U W * mask (g j).val U W = mask ((g i).val * (g j).val) U W
    unfold mask
    split
    · rfl
    · exact zero_mul _
  let C : Bank A (Space E D) := ⟨c,hc,hmul⟩
  refine ⟨⟨C,he,C.models he ?_,?_⟩⟩
  · intro U w hw v
    let b (i : ℕ) := C.decode (v i) U
    funext W
    have atW (m : Word) : m.eval b W = m.eval (fun i => b i W) :=
      Word.map_eval (fun x : Space E D => x W) rfl (fun _ _ => rfl) b m
    refine (atW _).trans (Eq.trans ?_ (atW _).symm)
    by_cases hWU : W = U ∧ ¬TrivialLaw.{0} (shortTheory E W)
    · have hwt : w ∈ shortTheory E W := by
        rw [hWU.1]
        exact Set.mem_insert_of_mem _ (U.up inf_le_right hw)
      exact models_of_tests (node_tests _ z (D W) hWU.2) (short_nil E W)
        (node_nil _ z (D W)) w hwt _
    · have hz' (i : ℕ) : b i W = 0 := by
        let : Nonempty V := ⟨z⟩
        change mask (g (C.pick (v i) U)).val U W = 0
        exact ite_eq_right hWU
      have van (m : Word) : m.eval (fun i => b i W) = 0 := by
        induction m with
        | zero => rfl
        | var i => exact hz' i
        | mul x y h₁ _ => rw [Word.eval,h₁,zero_mul]
      exact (van _).trans (van _).symm
  · intro k
    obtain ⟨i,hi⟩ := rep (hr (Set.mem_insert_of_mem _ (Set.mem_range_self k)))
    rw [hi]
    exact c.hasRep i

theorem dense {x y : A} (h : ∀ q, ⊥ < q → q ≤ x → ∃ r, ⊥ < r ∧ r ≤ q ∧ r ≤ y) : x ≤ y := by
  rw [← compl_compl y,le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  by_contra hn
  obtain ⟨r,hr,hq,hy⟩ := h _ (lt_iff_le_not_ge.mpr ⟨bot_le,hn⟩) inf_le_left
  exact hr.not_ge ((le_inf hy (hq.trans inf_le_right)).trans_eq inf_compl_eq_bot)

namespace Host
variable (B : Host E D) {p : A} {x y : Space E D}

def Represents (B : Host E D) (p : A) (x : Space E D) (a : Point A) : Prop :=
  B.C.object.has p a ∧ p ≤ B.C.v.eqv (B.C.decode a) (mask x)

theorem localName (p : A) (x : Space E D)
    (h : ∀ q, ⊥ < q → q ≤ p → ∃ r, ⊥ < r ∧ r ≤ q ∧ ∃ k, ∀ U : Ultra A, U.holds r →
      x U = constructorAt E D k U) : ∃ a, B.Represents p x a := by
  let y (U : Ultra A) : Space E D := if U.holds p then mask x U else 0
  have hy : B.C.covered y := by
    apply Pad.split p
    · apply dense
      intro q hq hqp
      obtain ⟨r,hr,hrq,k,hk⟩ := h _ hq (hqp.trans inf_le_right)
      have hv : r ≤ B.C.v.eqv y (mask (constructorAt E D k)) := by
        refine (B.read r).ge.trans (B.C.v.mono fun U hu => ?_)
        change y U = _
        rw [show y U = mask x U from ite_eq_left (U.up (hrq.trans (hqp.trans inf_le_right)) hu)]
        funext W
        unfold mask
        split
        · next hc => rw [hc.1]; exact hk U hu
        · rfl
      refine ⟨r,hr,hrq,?_⟩
      have ht := B.pure k
      unfold Palette.covered at ht
      refine (le_inf le_rfl (le_top.trans ht)).trans ?_
      rw [inf_iSup_eq]
      exact iSup_mono fun i => B.C.v.trans (inf_le_left.trans hv) inf_le_right
    · have hz : pᶜ ≤ B.C.v.eqv y 0 := (B.read _).ge.trans (B.C.v.mono fun U hu =>
        show y U = 0 from ite_eq_right ((U.neg _).mp hu))
      have ht := B.C.zero
      unfold Palette.covered at ht
      refine inf_le_right.trans ((le_inf le_rfl (le_top.trans ht)).trans ?_)
      rw [inf_iSup_eq]
      exact iSup_mono fun i => B.C.v.trans (inf_le_left.trans hz) inf_le_right
  exact ⟨B.C.encode y,B.C.mem hy,B.C.v.trans (B.C.decoded hy)
    ((B.read p).ge.trans (B.C.v.mono fun U hu => show y U = mask x U from ite_eq_left hu))⟩

end Host
end IU.Model1636.Hosts.Semi.Nodes
