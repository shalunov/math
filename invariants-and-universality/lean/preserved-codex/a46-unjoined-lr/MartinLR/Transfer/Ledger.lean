import MartinLR.Transfer.Clopen
import RR.ModelPile

/-! Integer fibers of the affine inverse. An output prefix with d
offsets is charged to input prefixes with d+1 possible remainders.
No approximation loss is paid per row. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting RR.Internal.Cubical

namespace Affine
variable {u v x y z q r t d w : N M}

def Account (d w y u x r : N M) :=
  d*y + w + u = (d+1)*x + r

theorem encode_lt (a : u < d) (b : y < q) : d*y+u < d*q := by
  have g := monotone d (Sle.mpr b)
  rw [succ_add,show d*(y+1)=d*y+d by grind] at g
  exact tll (strictR _ a) g

theorem decode (a : u < d) (b : v < d) (h : d*x+u=d*y+v) :
    x=y ∧ u=v := by
  have l : x ≤ y := (total _ _).resolve_right fun s =>
    nlt (ll (leP _ _) (.inl h)) (encode_lt b s)
  have k : y ≤ x := (total _ _).resolve_right fun s =>
    nlt (ll (leP _ _) (.inl h.symm)) (encode_lt a s)
  have z := anti l k
  rw [z] at h
  exact ⟨z,cancel h⟩

theorem account_exists (a : u < d) (b : y < q) (f : w < q) :
    ∃ x r, x < q ∧ r < d+1 ∧ Account d w y u x r := by
  let k := d*y+w+u
  have bound : k < (d+1)*q := by
    unfold k
    rw [show d*y+w+u=d*y+u+w by grind,show (d+1)*q=d*q+q by grind]
    exact llt (monoL _ (le_of_lt (encode_lt a b))) (strictR _ f)
  let P := fun j => k < (d+1)*j
  have p : LocalPred M P := fun j => (Num.const _).lt (timesD (Num.const _) j)
  obtain ⟨i,e,g⟩ := Machine.least (P:=P) (p (Num.norm (V.root M))) ⟨q,bound⟩
  have l : i ≤ q := (total _ _).resolve_right fun h => g _ h bound
  rcases casesN i with rfl|⟨i,rfl⟩
  · exact (lt0 k (by simpa only [P,←mul_eq,times_zero] using e)).elim
  have h := (total ((d+1)*i) k).resolve_right (g i (next _))
  obtain ⟨r,v⟩ := apart h
  refine ⟨i,r,Sle.mp l,?_,v⟩
  unfold P at e
  rw [v,succ_add,show (d+1)*(i+1)=(d+1)*i+(d+1) by grind] at e
  exact (total _ _).resolve_left fun s => nlt (monoR _ s) e

theorem account_unique (a : r < d+1) (b : t < d+1) (e : Account d w y u x r)
    (f : Account d w y u z t) : x=z ∧ r=t := decode a b (e.symm.trans f)

theorem account_inj (a : u < d) (b : v < d) (e : Account d w y u x r)
    (f : Account d w z v x r) : y=z ∧ u=v := by
  have h := e.trans f.symm
  rw [show d*y+w+u=w+(d*y+u) by grind,show d*z+w+v=w+(d*z+v) by grind] at h
  exact decode a b (cancel h)

def Bracket (d w x y : N M) :=
  d*y + w ≤ (d+1)*(x+1) ∧ (d+1)*x ≤ d*(y+1)+w+1

theorem account_bracket (a : u < d) (b : r < d+1) (e : Account d w y u x r) :
    Bracket d w x y := by
  have c := le_of_lt a
  have g := le_of_lt b
  have p := zle r
  have q := zle u
  have h := zle (1:N M)
  unfold Account at e
  unfold Bracket
  rw [show (d+1)*(x+1)=(d+1)*x+(d+1) by grind,
    show d*(y+1)+w+1=d*y+w+d+1 by grind]
  grind

theorem mul_stretch (a b k : N M) : stretch (a*b) k = a*stretch b k := by
  change stretch (times a b) k = times a (stretch b k)
  rw [times_comm,times_comm a,times_scale]

theorem rank_high (x : Real M) (n k : N M) :
    rank x (plus n k)+1 ≤ stretch (rank x n+1) k := by
  simp only [←succ_add]
  exact Sle.mpr (rank_grow _ (next _) _)

theorem smaller {a b t : Real M} {i j : N M} (l : i ≤ j)
    (e : Bracket d (rank t j) (rank a j) (rank b j)) :
    Bracket d (rank t i) (rank a i) (rank b i) := by
  obtain ⟨k,rfl⟩ := apart l
  constructor
  · apply cancel_stretch (n:=k)
    change stretch (plus _ _) _ ≤ _
    rw [stretch_add,mul_stretch,mul_stretch]
    exact ll (sum_mono (monotone _ (rankLower _ _ _)) (rankLower _ _ _))
      (ll e.1 (monotone _ (rank_high _ _ _)))
  apply cancel_stretch (n:=k)
  rw [show d*(rank b i+1)+rank t i+1=plus (d*(rank b i+1)) (rank t i+1) by
    rw [plus_eq]; grind,stretch_add,mul_stretch,mul_stretch]
  have h := e.2
  rw [show d*(rank b (plus i k)+1)+rank t (plus i k)+1=
    plus (d*(rank b (plus i k)+1)) (rank t (plus i k)+1) by simp only [plus_eq]; grind] at h
  exact ll (monotone _ (rankLower _ _ _)) (ll h
    (sum_mono (monotone _ (rank_high _ _ _)) (rank_high _ _ _)))

theorem bracket_cell (h : Bracket d w x y) : Cell d x w y q :=
  ⟨fun _ => h.1,fun _ => h.2⟩

end Affine
end MartinLR.Transfer
