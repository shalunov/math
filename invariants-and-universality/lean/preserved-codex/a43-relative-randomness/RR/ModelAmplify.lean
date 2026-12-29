import RR.ModelOpenProbe
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

variable {X Y : N M → Real M → Real M} {w t l : N M}
variable {L K : N M → N M → Real M} {b : N M}

def widen (p : Coins w) (z : Coins l) (L : N M → N M → Real M) (i j : N M) :=
  sampled p L i (sample (look z.list j))

theorem widenD (p : Coins w) (z : Coins l) (u : LawsD L) :
    LawsD (widen p z L) := fun i j => sampledD p u i (sampleD ((Num.const _).look j))

theorem widen_eq (p : Coins w) (z : Coins l) (e : p.width ≤ z.width)
    (L : N M → N M → Real M) (i : N M) (y : Real M) :
    widen p z L i (Grid.digit z y) = L i (Grid.digit p y) := by
  rw [widen,(Grid.digit_get _ _).2]
  exact (sampled_eq p L i ((agreeCyl (sample_mem _)).mono e)).symm

theorem paired_wide (ad : AD M) (c : Coins m) (u : FamilyD M X) (v : FamilyD M Y)
    (n t k b r : N M) :
    ∃ (d : N M) (p : Coins (pow (plus r d))) (L K : N M → N M → Real M),
      p.width = plus r d ∧ Paired c X Y n t k b p L K := by
  obtain ⟨U,d,p,L,K,g,a,z,w,e⟩ := common_seed ad u v n k (plus b n)
  obtain ⟨c',f⟩ := coins_at (plus r d)
  have l : p.width ≤ c'.width := by rw [g,f]; exact leQ _ _
  have j : LawsD (widen p c' L) := widenD p c' a
  have o : LawsD (widen p c' K) := widenD p c' z
  have h (y) (v : ¬OpenAt U 0 y) :
      Matches c' n k X (widen p c' L) y ∧ Matches c' n k Y (widen p c' K) y :=
    ⟨fun i t => (widen_eq p c' l L i y).trans ((e y v).1 i t),
      fun i t => (widen_eq p c' l K i y).trans ((e y v).2 i t)⟩
  obtain ⟨E,q,o'⟩ := lanes_price ad n (openR _ _) w
  refine ⟨d,c',_,_,f,j,o,⟨U,w,h⟩,E,q,?_⟩
  intro y l'
  have a' (i) (t : i < n) := h (lane (S i) y) (fun r => l' (o' _ ⟨i,t,r⟩))
  exact ⟨stream_matches c c' u j (fun i h => (a' i h).1) _,
    stream_matches c c' v o (fun i h => (a' i h).2) _⟩

theorem times_one (n : N M) : times n 1 = n := by
  apply D.ind (r:=fun i => times i 1 = i) _ (times0 _) _ n
  · let i := Num.norm (V.root M)
    exact (timesD i (Num.const _)).eq i
  intro i h
  rw [timesS,h,plus_one]

theorem times_comm (n m : N M) : times n m = times m n := by
  apply D.ind (r:=fun i => times i m = times m i) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (timesD i (Num.const _)).eq (timesD (Num.const _) i)
  · rw [times0,times_zero]
  intro i h
  rw [timesS,h,←plus_one i,times_add,times_one]

theorem power_left (n m : N M) : times (pow n) m = stretch m n := by
  rw [pow,times_shift,times_comm,times_one]

theorem power_right (n m : N M) : times m (pow n) = stretch m n := by
  rw [times_comm,power_left]

theorem normalize (x y P z q a l d : N M) (h : pow l = times (times P (pow q)) z)
    (r : times (pow d) x ≤ plus (times (pow d) y) (times (times P a) z)) :
    Debit l x y (plus d q) a := by
  rw [power_left,power_left] at r
  have e : stretch a l = stretch (times (times P a) z) q := by
    rw [←power_right,h,←power_right,←Grid.chain P (pow q),Grid.chain a P,
      times_comm a P,times_comm (pow q) z,Grid.chain]
  unfold Debit
  rw [stretch_assoc,stretch_assoc,e,←stretch_add]
  exact stretch_mono _ r

end Shift
end Lottery
end Listing
end RR.Internal
