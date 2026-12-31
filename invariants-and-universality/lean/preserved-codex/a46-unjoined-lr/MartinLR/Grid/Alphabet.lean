import MartinLR.Grid.Inspect
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 235000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Alphabet
open Computes
variable {o : Fn M}

def Valid (n x : N M) :=
  (∀ i, i < pow n → Level n (look x i)) ∧
  (∀ i, i < pow n → ∀ j, j < pow n → ¬(look x i = look x j ∧ ¬ i = j)) ∧
  (∀ w, w < S (lastWord n) → ¬(Level n w ∧ ¬∃ i, i < pow n ∧ look x i = w))

theorem validPC (o : Fn M) : Check o (fun y => Valid (lo y) (hi y)) := by
  unfold Valid
  apply Check.both
  · apply checkEvery _ (powerPC ident.left)
    exact levelPC ident.left.left (ident.left.right.look ident.right)
  apply Check.both
  · apply checkEvery _ (powerPC ident.left)
    apply checkEvery _ (powerPC ident.left.left)
    have t := ident (o:=o) |>.left.left.right
    exact ((Check.eq (t.look ident.left.right) (t.look ident.right)).both
      (Check.eq ident.left.right ident.right).neg).neg
  apply checkEvery _ (lastWordPC ident.left).succ
  apply Check.neg
  apply Check.both (levelPC ident.left.left ident.right)
  apply Check.neg
  apply checkSome _ (powerPC ident.left.left)
  exact Check.eq (ident.left.left.right.look ident.right) ident.left.right

theorem valid_iff : Valid n x ↔ Lists (Level n) (pow n) (look x) := by
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨fun i j hi hj h => not_not.mp (fun v => b i hi j hj ⟨h,v⟩),fun w => ⟨?_,?_⟩⟩
    · intro z
      exact not_not.mp (fun u => c _ (ltS.mpr (level_le _ _ z)) ⟨z,u⟩)
    rintro ⟨i,e,rfl⟩
    exact a i e
  intro a
  exact ⟨fun _ l => a.has l,fun i hi j hj z => z.2 (a.1 _ _ hi hj z.1),
    fun w _ z => z.2 ((a.2 _).mp z.1)⟩

theorem all (o : Fn M) :
    ∃ l : Fn M, Computes o l ∧ ∀ n, Lists (Level n) (pow n) (look (l n)) := by
  have v (n : N M) : ∃ x, Valid n x := by
    obtain ⟨w,h⟩ := level_count n
    let x := tab (pow n) (val M w)
    have b (i) (c : i < pow n) : look x i = val M w i := look_tab (fnVal M w) c
    refine ⟨x,valid_iff.mpr ⟨fun i j p q t =>
      h.1 _ _ p q ((b i p).symm.trans (t.trans (b j q))),fun y => ?_⟩⟩
    rw [h.2]
    exact ⟨fun ⟨i,c,e⟩ => ⟨i,c,(b i c).trans e⟩,fun ⟨i,c,e⟩ => ⟨i,c,(b i c).symm.trans e⟩⟩
  obtain ⟨l,e,v⟩ := choose_check (P:=Valid) (validPC o) v
  exact ⟨l,e,fun i => valid_iff.mp (v i)⟩

theorem clip_sum {P : N M → Prop} (w : Inside f) (v : Lists (Level n) (pow n) f)
    (a : Inside g) (b : Lists P m g) (z : ∀ x, P x → Level n x) (q : N M) :
    sigma (pow n) (fun i => bit (Clip g m q (f i))) ≤ q := by
  have d : LocalPred M (Clip g m q) := by
    intro Γ A I i
    let t := Num.norm (V.last A)
    exact D.exN ((t.lt (Num.const _)).and ((t.lt (Num.const _)).and
      (((FnV.fixed a).call t).eq i.up)))
  have y := finite_level (n:=n) d (fun _ ⟨i,h,_,e⟩ => z _ ((b.2 _).mpr ⟨i,h,e⟩))
  have p : LocalPred M (fun i => Clip g m q (f i)) := fun i => d ((FnV.fixed w).call i)
  unfold bit
  rw [tally_eq]
  exact ll ((tally_card p (pow n)).le y w (fun _ c => c.1)
    (fun _ _ e h => v.1 _ _ e.2 h.2)) (clipped_bound a b z q)
end Schedule.Alphabet

end MartinLR.Grid
