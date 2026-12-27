import IU1077ExcursionSteps
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- A local test on a finite history. At every odd position the
history takes the T turn. A nonfinal raw arrival must have the
stated actual bank mate, and the last raw arrival must be the named
free slot. No first-return or partner condition occurs in this test. -/
def ExcursionTo (a c : D.Address) (m : ℕ) (q : Fin (2*m+1) → D.Occ) : Prop :=
  0 < m ∧ q 0 = D.site a ∧ q (Fin.last (2*m)) = D.site (D.sigma c) ∧
  ∀ k : ℕ, ∀ hk : k < m,
    let i := q ⟨2*k,by omega⟩
    q ⟨2*k+1,by omega⟩ = D.T i ∧
    (k+1 < m → D.bankMate (D.rawMate i) = some (q ⟨2*(k+1),by omega⟩)) ∧
    (k+1 = m → D.rawMate i = D.site c)

theorem itinerary_certified (a : D.Address) :
    D.ExcursionTo a (D.pair a) (D.returnIndex a) (D.itinerary a) := by
  refine ⟨Nat.succ_pos _,D.itinerary_start a,D.itinerary_end a,?_⟩
  intro k hk
  dsimp only
  rw [D.itinerary_odd a k hk,D.itinerary_even a k hk]
  refine ⟨rfl,fun h => ?_,fun he => ?_⟩
  · exact (D.itinerary_internal a k (Nat.lt_of_succ_lt_succ h)).2.1
  have e : k = D.bankHops a := Nat.succ.inj he
  rw [e]
  exact (D.stage_read a).1

variable {D} {a c : D.Address} {m : ℕ} {q : Fin (2*m+1) → D.Occ}

/-- Read the even positions from the local bank tests alone. -/
theorem ExcursionTo.even (h : D.ExcursionTo a c m q) (k : ℕ) (hk : k < m) :
    q ⟨2*k,by omega⟩ = D.stage a k := by
  induction k with
  | zero => exact h.2.1
  | succ k ih =>
    have lt : k < m := by omega
    have bank := (h.2.2.2 k lt).2.1 hk
    rw [ih lt] at bank
    rw [D.stage_next,(D.J_read _).1]
    exact (D.B_some bank).1.symm

theorem ExcursionTo.odd (h : D.ExcursionTo a c m q) (k : ℕ) (hk : k < m) :
    q ⟨2*k+1,by omega⟩ = D.T (D.stage a k) :=
  (h.2.2.2 k hk).1.trans (congrArg D.T (h.even k hk))

/-- Any history passing the local tests reaches c at its first positive
free time. Each earlier positive even position is a bank destination. -/
theorem ExcursionTo.hit (h : D.ExcursionTo a c m q) : D.FirstHit a c m := by
  have exit : D.stage a m = D.site c := by
    have pos := h.1
    have lt : m-1 < m := by omega
    have e := (h.2.2.2 (m-1) lt).2.2 (by omega)
    rw [h.even _ lt] at e
    calc
      D.stage a m = D.stage a (m-1+1) := congrArg (D.stage a) (by omega)
      _ = D.site c := by rw [D.stage_next,(D.J_read _).1,e,D.B_site]
  refine ⟨⟨h.1,by rw [exit]; exact D.site_free c,?_⟩,exit⟩
  rintro (_|k) pos lt
  · exact (Nat.lt_irrefl _ pos).elim
  have e := (h.2.2.2 k (by omega)).2.1 lt
  rw [h.even (k+1) lt] at e
  exact fun free => free _ ((D.bank_some _ _).mp e).symm

theorem ExcursionTo.identifies (h : D.ExcursionTo a c m q) :
    c = D.pair a ∧ m = D.returnIndex a ∧ q (Fin.last (2*m)) = D.site (D.rho a) := by
  obtain ⟨ec,em⟩ := (D.firstHit_iff a c m).mp h.hit
  exact ⟨ec,em,h.2.2.1.trans (congrArg (fun b => D.site (D.sigma b)) ec)⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
