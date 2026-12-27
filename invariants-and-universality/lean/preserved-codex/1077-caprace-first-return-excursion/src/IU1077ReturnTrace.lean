import IU1077ReturnWord
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Actual positive and zero iterates of the permutation J. -/
def runJ (i : D.Occ) (k : ℕ) : D.Occ := (D.J : D.Occ → D.Occ)^[k] i

theorem runJ_zero (i : D.Occ) : D.runJ i 0 = i := rfl

theorem runJ_next (i : D.Occ) (k : ℕ) : D.runJ i (k+1) = D.J (D.runJ i k) :=
  Function.iterate_succ_apply' _ _ _

theorem runJ_skip (i : D.Occ) (k : ℕ) : D.runJ i (k+1) = D.runJ (D.J i) k :=
  Function.iterate_succ_apply _ _ _

/-- The even letters are raw arrivals. Each odd letter is a bank
arrival at the next iterate. The final raw arrival is read separately. -/
theorem follows_runJ {i j : D.Occ} {w : List (Hue × D.Occ)} {n : ℕ}
    (p : D.Follows i w j) (hc : w.map Prod.fst = colours n) :
    D.rawMate (D.runJ i n) = j ∧
    (∀ k ≤ n, w[2*k]? = some (.raw,D.rawMate (D.runJ i k))) ∧
    (∀ k < n, w[2*k+1]? = some (.bank,D.runJ i (k+1)) ∧
      D.bankMate (D.rawMate (D.runJ i k)) = some (D.runJ i (k+1))) := by
  induction n generalizing i w with
  | zero =>
    rcases w with _|⟨⟨c,u⟩,w⟩
    · cases hc
    change c :: w.map Prod.fst = [Hue.raw] at hc
    obtain ⟨rfl,hn⟩ := List.cons.inj hc
    have he := List.map_eq_nil_iff.mp hn
    subst w
    rw [Follows,Follows] at p
    obtain ⟨d,rfl⟩ := p
    have h := (D.rawMate_eq _ _).mpr d
    refine ⟨h,?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    rw [D.runJ_zero,h]
    rfl
  | succ n ih =>
    rcases w with _|⟨⟨c,u⟩,_|⟨⟨b,v⟩,w⟩⟩
    · cases hc
    · cases hc
    change c :: b :: w.map Prod.fst = Hue.raw :: Hue.bank :: colours n at hc
    obtain ⟨rfl,hs⟩ := List.cons.inj hc
    obtain ⟨rfl,ht⟩ := List.cons.inj hs
    rw [Follows,Follows] at p
    have hr := (D.rawMate_eq _ _).mpr p.1
    have hb := (D.bank_some _ _).mpr p.2.1
    have hj := D.J_hop p.1 p.2.1
    obtain ⟨last,raw,bank⟩ := ih p.2.2 ht
    refine ⟨by rw [D.runJ_skip,hj,last],?_,?_⟩
    · rintro (_|k) hk
      · rw [D.runJ_zero,hr]
        rfl
      rw [D.runJ_skip,hj,show 2*(k+1) = 2*k+1+1 by omega]
      exact raw k (by omega)
    rintro (_|k) hk
    · rw [D.runJ_skip,hj,D.runJ_zero,D.runJ_zero,hr]
      exact ⟨rfl,hb⟩
    rw [D.runJ_skip i (k+1),D.runJ_skip i k,hj,show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    exact bank k (by omega)

def stage (a : D.Address) (k : ℕ) := D.runJ (D.site a) k

theorem stage_next (a : D.Address) (k : ℕ) :
    D.stage a (k+1) = D.J (D.stage a k) := D.runJ_next _ _

theorem stage_read (a : D.Address) :
    D.rawMate (D.stage a (D.bankHops a)) = D.site (D.pair a) ∧
    (∀ k ≤ D.bankHops a, (D.returnWord a)[2*k]? = some (.raw,D.rawMate (D.stage a k))) ∧
    (∀ k < D.bankHops a, (D.returnWord a)[2*k+1]? = some (.bank,D.stage a (k+1)) ∧
      D.bankMate (D.rawMate (D.stage a k)) = some (D.stage a (k+1))) :=
  D.follows_runJ (D.returnWord_read a).1 (D.returnWord_read a).2.1

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
