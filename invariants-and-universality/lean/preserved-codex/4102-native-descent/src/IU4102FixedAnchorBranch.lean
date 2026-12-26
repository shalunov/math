import IU4102AnchoredBranch
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def FixedBranchDigit (L W R E K i d p₀ n h k : V) : Prop :=
  (n ∈ d ∧ val p₀ n k) ∨ (n ∉ d ∧ LeastAcceptedDigit L W R E K i n h k)

def fixedBranchDigitF (L W R E K i d p₀ n h k : Nat) : F :=
  alt (both (.mem n d) (valF p₀ n k)) <|
    both (.imp (.mem n d) .bot) (leastAcceptedDigitF L W R E K i n h k)

theorem fixedBranchDigitS (s : Nat → V) (L W R E K i d p₀ n h k : Nat) :
    sat (fixedBranchDigitF L W R E K i d p₀ n h k) s ↔
      FixedBranchDigit (s L) (s W) (s R) (s E) (s K) (s i) (s d) (s p₀) (s n) (s h) (s k) := by
  simp only [fixedBranchDigitF,FixedBranchDigit,orS,andS,sat,valS,leastAcceptedDigitS,Not]

theorem fixedBranchDigitTotal (H : ZF V) {w L W R E K i d p₀ : V}
    (hw : omega w) (pre : maps p₀ d w)
    (supply : ∀ n, n ∈ w → n ∉ d → ∀ h, maps h n w →
      ∃ k, k ∈ w ∧ DigitAccepted L W R E K i n h k) :
    stepFn (FixedBranchDigit L W R E K i d p₀) w w := by
  intro n nw h hh
  by_cases nd : n ∈ d
  · obtain ⟨k,eq⟩ := pre.2 n nd
    exact ⟨k,(typed pre (x := n) ((eq k).mpr rfl)).2,fun l _ =>
      ⟨fun e => e.elim (fun e' => (eq l).mp e'.2) (fun e' => (e'.1 nd).elim),
        fun e => .inl ⟨nd,(eq l).mpr e⟩⟩⟩
  · obtain ⟨k,kw,eq⟩ := leastAcceptedDigitExists H hw (supply n nw nd h hh)
    exact ⟨k,kw,fun l lw => ⟨fun e => e.elim (fun e' => (nd e'.1).elim) (fun e' => (eq l lw).mp e'.2),
      fun e => .inr ⟨nd,(eq l lw).mpr e⟩⟩⟩

/-- Extends the same literal fixed finite word, not merely an
equivalent tuple of node values. The all-parent supply is needed
only *after* the fixed word, and every subsequent requested
class is matched in the original physical addressed evaluator. -/
theorem actualFixedAnchorBranch (H : ZF V) {w L W R E K i d p₀ : V}
    (hw : omega w) (dw : d ∈ w) (pre : maps p₀ d w)
    (supply : ∀ n, n ∈ w → n ∉ d → ∀ h, maps h n w →
      ∃ k, k ∈ w ∧ DigitAccepted L W R E K i n h k) :
    ∃ p, maps p w w ∧ past p d p₀ ∧ ∀ n, n ∈ w → n ∉ d →
      ∃ t, PhysicalPrefix w p n t ∧ WordSymbol L W R E K i n t := by
  obtain ⟨p,hp,rec⟩ := play H (omegaOrd H hw) (FixedBranchDigit L W R E K i d p₀)
    (fixedBranchDigitF 3 4 5 6 7 8 9 10 2 1 0)
    (push L (push W (push R (push E (push K (push i (push d fun _ => p₀)))))))
    (by intros; simp only [fixedBranchDigitS,push]) (fixedBranchDigitTotal H hw pre supply)
  have digits (n : V) (nd : n ∈ d) (x : V) (nx : val p n x) : val p₀ n x := by
    obtain ⟨h,bh⟩ := pastExists H p n
    exact (rec n ((omegaOrd H hw).1 d dw n nd) h bh x nx).elim
      And.right (fun e => (e.1 nd).elim)
  refine ⟨p,hp,?_,?_⟩
  · intro q
    constructor
    · intro qp
      obtain ⟨n,x,nd,_,qx⟩ := pre.1 q qp
      obtain ⟨y,py⟩ := total hp ((omegaOrd H hw).1 d dw n nd)
      have e := unique pre (digits n nd y py) ⟨q,qp,qx⟩
      obtain ⟨r,rp,ry⟩ := py
      have eq := pairEq H qx (e ▸ ry)
      exact ⟨eq.symm ▸ rp,n,nd,x,qx⟩
    · rintro ⟨qp,n,nd,x,qx⟩
      obtain ⟨q',q'p,q'x⟩ := digits n nd x ⟨q,qp,qx⟩
      exact (pairEq H qx q'x).symm ▸ q'p
  · intro n nw nd
    obtain ⟨h,bh⟩ := pastExists H p n
    obtain ⟨k,nk⟩ := total hp nw
    rcases rec n nw h bh k nk with ⟨e,_⟩|⟨_,⟨t,ap,st⟩,_⟩
    · exact (nd e).elim
    · exact ⟨t,prefixAppendExact H hw nw hp bh nk ap,st⟩

end IU4102.Native
