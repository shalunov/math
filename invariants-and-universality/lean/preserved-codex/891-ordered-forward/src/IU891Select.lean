import IU891PrefixLaw
import IU881Expose

/-! Internal injective tape selections, retaining the original IU881 rows. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

theorem read_bit (z : Real M) (i n : N M) : bit (row M z i) n = bit z (cp i n) := by
  unfold bit
  rw [row_spec]

theorem row_fair (i : N M) (P : Real M → Prop) :
    Fair M (fun z => P (row M z i)) ↔ Fair M P := by
  have d : Inside (cp i) := graph_exists ((Num.const i).cp (Num.norm (V.root M)))
  have e (z : Real M) : row M z i = selectBits (cp i) z :=
    Real.by_bit fun n => (read_bit z i n).trans (select_bit d z n).symm
  exact (fair_congr (q:=fun z => P (selectBits (cp i) z)) (fun z => by rw [e z])).trans
    (select_fair d (fun _ _ h => (cp_inj h).2) P)

def twoAddress (i j k : N M) :=
  if hi (div2 k) = 0 then cp i (lo (div2 k)) else cp j (lo (div2 k))

theorem two_inside (i j : N M) : Inside (twoAddress i j) := by
  have d := (compDiv (fun _ : N M => 0)).1
  have u := (FnV.fixed d).call (Num.norm (V.root M))
  exact graph_exists (Num.cond (u.hi.eq (Num.const _))
    ((Num.const _).cp u.lo) ((Num.const _).cp u.lo))

theorem two_even (i j k : N M) : twoAddress i j (ev k) = cp i k := by
  rw [twoAddress,div_even,hi_cp,lo_cp,ite_eq_left rfl]

theorem two_odd (i j k : N M) : twoAddress i j (S (ev k)) = cp j k := by
  rw [twoAddress,div_odd,hi_cp,lo_cp,ite_eq_right nz]

theorem two_inj (ne : i ≠ j) (m n : N M) (h : twoAddress i j m = twoAddress i j n) :
    m = n := by
  rcases parity m with ⟨a,rfl|rfl⟩ <;> rcases parity n with ⟨b,rfl|rfl⟩
  · rw [two_even,two_even] at h
    rw [(cp_inj h).2]
  · rw [two_even,two_odd] at h
    exact (ne (cp_inj h).1).elim
  · rw [two_odd,two_even] at h
    exact (ne (cp_inj h).1.symm).elim
  · rw [two_odd,two_odd] at h
    rw [(cp_inj h).2]

theorem two_front (i j : N M) (x : Real M) :
    frontTape (selectBits (twoAddress i j) x) = row M x i := by
  apply Real.by_bit
  intro k
  rw [frontTape,select_bit (ev_in M),select_bit (two_inside i j),two_even,read_bit]

theorem two_back (i j : N M) (x : Real M) :
    backTape (selectBits (twoAddress i j) x) = row M x j := by
  apply Real.by_bit
  intro k
  rw [backTape,select_bit (odd_in M),select_bit (two_inside i j),two_odd,read_bit]

theorem two_joint (ne : i ≠ j) (P : Real M → Real M → Prop) :
    Fair M (fun z => P (row M z i) (row M z j)) ↔ joint P := by
  unfold joint
  rw [← select_fair (two_inside i j) (two_inj ne) (fun z => P (frontTape z) (backTape z))]
  exact fair_congr fun _ => by rw [two_front,two_back]

/-- A total injective internal row roster need not exhaust omega. -/
def addresses (σ : Fn M) (n : N M) := cp (σ (lo n)) (hi n)

theorem addresses_in {σ : Fn M} (d : Inside σ) : Inside (addresses σ) :=
  graph_exists (((FnV.fixed d).call (Num.norm (V.root M)).lo).cp (Num.norm (V.root M)).hi)

theorem addresses_inj {σ : Fn M} (inj : ∀ i j, σ i = σ j → i = j)
    (i j : N M) (e : addresses σ i = addresses σ j) : i = j := by
  obtain ⟨a,b⟩ := cp_inj e
  apply (IU882.split_all i).symm.trans
  rw [inj _ _ a,b,IU882.split_all]

theorem roster_row {σ : Fn M} (d : Inside σ) (z : Real M) (k : N M) :
    row M (selectBits (addresses σ) z) k = row M z (σ k) := by
  apply Real.by_bit
  intro n
  rw [read_bit,select_bit (addresses_in d),addresses,lo_cp,hi_cp,read_bit]

theorem roster_fair {σ : Fn M} (d : Inside σ) (inj : ∀ i j, σ i = σ j → i = j)
    (P : Real M → Prop) :
    Fair M (fun z => P (selectBits (addresses σ) z)) ↔ Fair M P :=
  select_fair (addresses_in d) (addresses_inj inj) P

end IU891.Ordered
