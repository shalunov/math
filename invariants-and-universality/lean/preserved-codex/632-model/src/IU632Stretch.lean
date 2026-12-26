import IU632Bound
import IU632Orbit

/-! Code eventual equality by equality of two independently shifted tails.
Each block starts with 0,1, then one data bit and a growing gap of zeros. -/
open IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 600000

namespace Stretch
open Classical
variable {i j n r s : N M} {x y : Real M}

def spot (n : N M) := tri (S (S n))
def Flag (x : Real M) (j : N M) :=
  ∃ n, j = S (spot n) ∨ j = S (S (spot n)) ∧ M.mem n.v x.v
def word (x : Real M) (j : N M) : N M := if Flag x j then 1 else 0
def pack (x : Real M) := tape (word x)

theorem fn_word (M : Model.{u}) : FnV (base M) (fun z => word (view M z)) := by
  unfold FnV word Flag spot
  fw

theorem same (x y : Real M) (i j : N M) :
    bit (pack x) i = bit (pack y) j ↔ (Flag x i ↔ Flag y j) := by
  have h (r : Real M) : Inside (word r) := by
    have e := (fn_word M).internal r.v
    rwa [view_eq] at e
  unfold pack
  rw [(h x).bit_tape, (h y).bit_tape]
  by_cases a : Flag x i <;> by_cases b : Flag y j <;>
    simp [word, a, b, nz, nz.symm]

theorem mono (h : i ≤ j) : spot i ≤ spot j := monoT (monoS (monoS h))

theorem spacing (n : N M) : spot (S n) = S (S (S (plus (spot n) n))) := by
  unfold spot
  rw [ts, ps, ps, ps]

theorem room (h : i < j) : S (S (spot i)) < spot j := by
  apply tll _ (mono (Sle.mpr h))
  rw [spacing]
  exact ltS.mpr (monoS (monoS (leP _ _)))

theorem isolated (x : Real M) (n : N M) : ¬ Flag x (spot n) := by
  rintro ⟨i, e⟩
  rcases total n i with h|h
  · have a := mono h
    rcases e with e|⟨e, _⟩
    · exact ne_of_lt (llt a (next _)) e
    · exact ne_of_lt (llt a (trans (next _) (next _))) e
  · rcases e with e|⟨e, _⟩
    · exact ne_of_lt (trans (next _) (room h)) e.symm
    · exact ne_of_lt (room h) e.symm

theorem recognize (a : ¬ Flag x j) (b : Flag x (S j)) : ∃ n, j = spot n := by
  rcases b with ⟨n, e|⟨e, _⟩⟩
  · exact ⟨n, injS e⟩
  · exact (a ⟨n, .inl (injS e)⟩).elim

theorem datum (x : Real M) (n : N M) : Flag x (S (S (spot n))) ↔ M.mem n.v x.v := by
  refine ⟨?_, fun h => ⟨n, .inr ⟨rfl, h⟩⟩⟩
  rintro ⟨i, e|⟨e, h⟩⟩
  · exact (isolated x i ⟨n, .inl (injS e).symm⟩).elim
  · have eq := injS (injS e)
    have inj : n = i := anti
      ((total _ _).resolve_right fun u => ne_of_lt
        (trans (trans (next _) (next _)) (room u)) eq.symm)
      ((total _ _).resolve_right fun u => ne_of_lt
        (trans (trans (next _) (next _)) (room u)) eq)
    exact inj.symm ▸ h

theorem beyond (n : N M) : n ≤ spot n :=
  ll (.inr (trans (next _) (next _))) (leT _)

theorem rejoin (h : i ≤ j) : plus i (cut j i) = j := by
  apply D.ind (r:=fun i => ∀ j, i ≤ j → plus i (cut j i) = j) _ _ _ i j h
  · fw
  · intro j _
    rw [cut0, zp]
  intro k ih j u
  rcases casesN j with rfl|⟨m, rfl⟩
  · exact (lt0 _ (Sle.mp u)).elim
  · rw [cutss, sp, ih m (ltS.mp (Sle.mp u))]

/-- With a positive shift, the start of block s would have to move
strictly between consecutive starts s and s+1. -/
theorem no_shift (h : ∀ n, Flag x (plus r n) ↔ Flag y (plus s n)) : ¬ r < s := by
  intro lt
  let j := cut (spot s) r
  have e : plus r j = spot s := rejoin (ll (le_of_lt lt) (beyond s))
  have left : spot s < plus s j := by
    rw [← e, comm r j, comm s j]
    exact strictR _ lt
  have right : plus s j < spot (S s) := by
    have le : j ≤ spot s := e ▸ leQ r j
    rw [spacing, comm s j]
    exact llt (monoL s le) (trans (next _) (trans (next _) (next _)))
  have u := h j
  have v := h (S j)
  rw [e] at u
  rw [ps, ps, e] at v
  obtain ⟨m, hm⟩ := recognize (mt u.mpr (isolated x s)) (v.mp ⟨s, .inl rfl⟩)
  rw [hm] at left right
  rcases total m s with a|a
  · exact nlt (mono a) left
  · exact nlt (mono (Sle.mpr a)) right

theorem reflects (h : Tail (bit (pack x)) (bit (pack y))) : E0 x y := by
  obtain ⟨r, s, ht⟩ := h
  have h' (j) := (same x y _ _).mp (ht j)
  have eq : r = s := anti
    ((total r s).resolve_right (no_shift fun j => (h' j).symm))
    ((total s r).resolve_right (no_shift h'))
  subst s
  refine ⟨r, fun n hn => (bits_iff x y n).mpr ?_⟩
  have late : r ≤ S (S (spot n)) := ll (ll hn (beyond n)) (.inr (trans (next _) (next _)))
  have e := h' (cut (S (S (spot n))) r)
  rwa [rejoin late, datum, datum] at e

theorem preserves (h : E0 x y) : Tail (bit (pack x)) (bit (pack y)) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨spot r, spot r, fun j => (same _ _ _ _).mpr ?_⟩
  apply exists_congr
  intro i
  apply or_congr Iff.rfl
  apply and_congr_right
  intro e
  have late : r ≤ i := (total r i).resolve_right fun lt =>
    nlt (leP (spot r) j) (e.symm ▸ room lt)
  exact (bits_iff x y i).mp (hr i late)

end Stretch

theorem stretch (M : Model.{u}) :
    ∃ H : Real M → Real M, Acts H ∧ ∀ x y, Tail (bit (H x)) (bit (H y)) ↔ E0 x y :=
  ⟨Stretch.pack, acts_of_rv (Stretch.fn_word M).tape, fun _ _ =>
    ⟨Stretch.reflects, Stretch.preserves⟩⟩

end InvariantsUniversality.Chapter6.InternalJ
