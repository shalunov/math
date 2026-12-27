import DGReadback

/-! Exact rigidity for every aligned high-coordinate comparison.
No group witness or agreement of the old low bits is needed as a premise. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)
variable {t : ℕ} {g : Branch.Vector}

theorem signed_skew (ht : t+1 ≤ B.F.r) (hg : present T n t g) (j k : B.Out)
    (he : trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) k =
      act T (n+1) (t+1) g (trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) j))
    (p : B.Col) :
    trim (ht.trans (Nat.le_succ B.F.r)) (B.F.oldCode (stream T B k p)) =
      act T n (t+1) g (trim (ht.trans (Nat.le_succ B.F.r))
        (B.F.oldCode (stream T B j (toggle (parity g) p)))) := by
  have hs : switch B (toggle (parity g) p).divNat = switch B p.divNat := by
    obtain ⟨⟨c,z⟩,rfl⟩ := finProdFinEquiv.surjective p
    have he' : toggle (parity g) (finProdFinEquiv (c,z)) =
        finProdFinEquiv (toggle (parity g) c,toggle (parity g) z) := order_pair _ _ _
    have hf (a : B.Cell) (w : B.Time) : (finProdFinEquiv (a,w)).divNat = a :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a,w))
    rw [he',hf,hf,switch_toggle]
  rw [stream,stream,hs]
  exact B.skew ht hg _ _ (use_chart_action T B ht hg j k he _) p

theorem agree_of_action (ht : t+1 ≤ B.F.r) (hg : present T n t g) (j k : B.Out)
    (he : trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) k =
      act T (n+1) (t+1) g (trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) j)) :
    agrees T B ht j k (parity g) := by
  intro z i
  have hp : toggle (parity g) (toggle (parity g) z) = z := by
    rcases binary (parity g) with h|h <;> simp [h,toggle_one,toggle_zero]
  have hh := signed_skew T B ht hg j k he (toggle (parity g) z)
  rw [hp] at hh
  let r : B.Ix := i.castLE (ht.trans (Nat.le_succ _))
  have hv : B.F.oldCode (stream T B k (toggle (parity g) z)) r =
      B.F.oldCode (stream T B j z) r + sample T n (rho i.val g) := congrFun hh i
  change (split (prior n) (B.F.oldCode (stream T B j z) r)).2.val =
    (split (prior n) (B.F.oldCode (stream T B k (toggle (parity g) z)) r)).2.val
  rw [hv,split_shift]

theorem orientation (ht : t+1 ≤ B.F.r) (hg : present T n t g) (j k : B.Out)
    (he : trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) k =
      act T (n+1) (t+1) g (trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) j))
    (b : ZMod 2) (h : agrees T B ht j k b) : parity g = b := by
  let c : B.Cell := ⟨0,B.cells_pos⟩
  let i := Fin.last t
  let r : B.Ix := i.castLE (ht.trans (Nat.le_succ _))
  let x := useChart T B (switch B c) j
  let y := useChart T B (switch B c) k
  have hx : B.idAt x c r = B.idAt y (toggle b c) r := id_equal T B ht j k b h c i
  have hl := (B.id_fields hx).2.2
  have hi : r.val < B.F.r := i.isLt.trans_le ht
  have hm : B.select y (toggle b c) r = B.select x c r + sample T (n+1) g := by
    rw [B.selected_inherited _ _ _ hi,B.selected_inherited _ _ _ hi,← rho_same hg]
    exact congrFun (use_chart_action T B ht hg j k he (switch B c)) i
  rw [Channel.Bank.flipAt,Channel.Bank.flipAt,ite_eq_left hi,ite_eq_left hi,hm,
    sign_shift _ hg,toggle_add] at hl
  have hf : c = toggle (parity g) (toggle b c) := (toggle _).injective hl
  by_contra hn
  have he' : c ≠ c.rev := by
    intro h'
    have hh := congrArg Fin.val h'
    have := B.cells_four
    change 0 = B.cells - (0+1) at hh
    omega
  rcases binary (parity g) with h₁|h₁ <;> rcases binary b with h₂|h₂ <;>
    simp only [h₁,h₂,toggle_zero,toggle_one] at hf hn <;> contradiction

theorem signed_iff (ht : t+1 ≤ B.F.r) (ht' : t ≤ n+1) (hw : 3 ≤ B.F.groups.val)
    (j k : B.Out) (b : ZMod 2) :
    let h' := (ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide
    agrees T B ht j k b ↔
      ∃ g, present T n t g ∧ parity g = b ∧ trim h' k = act T (n+1) (t+1) g (trim h' j) := by
  intro h'
  constructor
  · intro h
    obtain ⟨g,hg,he⟩ := resolve T B ht ht' hw j k b h
    exact ⟨g,hg,orientation T B ht hg j k he b h,he⟩
  · rintro ⟨g,hg,rfl,he⟩
    exact agree_of_action T B ht hg j k he

end ToralAbC.Nested.DualGauge
