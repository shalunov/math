import MartinLR.Recovery.Determinant
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

theorem succ_stretch (a n : N M) :
    stretch (S a) n = stretch a n +ₙ pow n := by
  have e : S a = a +ₙ 1 := by rw [show (1:N M) = S 0 from rfl,ps,p0]
  rw [e,stretch_add]
  rfl

theorem upper_scaled (r : Real M) (l : i ≤ n) :
    stretch (rank r n) i ≤ stretch (S (rank r i)) n := by
  obtain ⟨k,rfl⟩ := apart l
  rw [comm i k,stretch_assoc,comm k i]
  exact stretch_mono _ (le_of_lt (rank_grow _ (next _) _))

theorem cut_scaled (a : X ≤ Y) (u : stretch X i +ₙ pow n ≤ stretch Y i) :
    pow n ≤ IU823FO.cut Y X *ₙ pow i := by
  rw [times_comm,times_pow]
  apply drop_add (a:=stretch X i)
  rwa [←stretch_add,fill a]

theorem strip_scaled (t : Strip i r) (l : i ≤ n) :
    interior (pow n) (rank r n) (pow i) := by
  constructor
  · rw [times_comm,times_pow]
    exact ll (stretch_mono n (Sle.mpr t.1)) (rank_mono r l)
  apply cut_scaled (le_of_lt (rank_bound r n))
  apply ll (monoL _ (upper_scaled r l))
  rw [←succ_stretch]
  have h := stretch_mono n (Sle.mpr t.2)
  rwa [pow,←stretch_assoc,comm i n,stretch_assoc] at h

theorem split_scaled (t : S (rank r i) < rank s i) (l : i ≤ n) :
    0 < IU823FO.cut (rank s n) (rank r n) ∧
    pow n ≤ IU823FO.cut (rank s n) (rank r n) *ₙ pow i := by
  have h := rank_later (trans (next _) t) l
  constructor
  · apply (total _ _).resolve_left
    intro e
    exact nlt ((IU823FO.cut_le ..).mp (anti e (zle _))) h
  apply cut_scaled (le_of_lt h)
  apply ll (monoL _ (upper_scaled r l))
  rw [←succ_stretch]
  exact ll (stretch_mono _ (Sle.mpr t)) (rank_mono s l)

def Separated (i : N M) (r s : Real M) :=
  Strip i r ∧ Strip i s ∧ S (rank r i) < rank s i

theorem separated_later (t : S (rank r i) < rank s i) (l : i ≤ n) :
    S (rank r n) < rank s n := by
  have e : stretch (rank r n) i < stretch (S (rank r i)) n := by
    obtain ⟨j,rfl⟩ := apart l
    rw [comm i j,stretch_assoc,comm j i]
    exact stretch_lt i (rank_grow r (next _) j)
  have y := strictR (pow n) e
  rw [comm (pow n),comm (pow n)] at y
  have a := tll y
    (show stretch (S (rank r i)) n +ₙ pow n ≤ stretch (rank s n) i by
      rw [←succ_stretch]
      exact ll (stretch_mono _ (Sle.mpr t)) (rank_mono s l))
  apply (total _ _).resolve_left
  intro w
  have q := stretch_mono i w
  rw [succ_stretch] at q
  exact nlt (ll q (monoR _ (FirstJump.Coding.Internal.scale_order _ l))) a
end Triangle
end MartinLR.Recovery
