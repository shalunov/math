import MartinLR.Recovery.Program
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

def Strip (n : N M) (r : Real M) := 0 < rank r n ∧ S (rank r n) < pow n

theorem strip_mono (h : Strip i r) (e : i ≤ n) : Strip n r := by
  obtain ⟨k,rfl⟩ := apart e
  constructor
  · have a := stretch_lt (i +ₙ k) h.1
    rw [zero_stretch] at a
    have b := tll a (rank_mono r (leP i k))
    exact (total _ _).resolve_left (fun j => nlt (stretch_mono i j)
      (by rwa [zero_stretch]))
  have g := stretch_lt k h.2
  have c := llt (Sle.mpr (rank_grow r (next (rank r i)) k)) g
  rwa [pow,stretch_assoc]

theorem strip_exists (h : MartinLof x r) : ∃ n, Strip n r := by
  have a : ∃ i, bit r i = 1 := by
    apply Classical.byContradiction
    intro e
    exact random_not_le h (constant_tail x (n:=0) (k:=0)
      (fun i _ => (FirstJump.Minima.Internal.bit_cases r i).resolve_right fun q => e ⟨_,q⟩))
  obtain ⟨i,d⟩ := a
  have b : ∃ j, S i ≤ j ∧ bit r j = 0 := by
    apply Classical.byContradiction
    intro e
    exact random_not_le h (constant_tail x (n:=S i) (k:=1)
      (fun j l => (FirstJump.Minima.Internal.bit_cases r j).resolve_left fun q => e ⟨_,l,q⟩))
  obtain ⟨j,l,v⟩ := b
  refine ⟨S j,?_,?_⟩
  · have p : 0 < rank r (S i) := by
      rw [rank_next,appendBit,d,ite_eq_right nz]
      exact ltS.mpr (zle _)
    have e := stretch_lt (S j) p
    rw [zero_stretch] at e
    have u := tll e (rank_mono r (ll l (le_of_lt (next j))))
    exact (total _ _).resolve_left (fun q => nlt (stretch_mono (S i) q)
      (by rwa [zero_stretch]))
  rw [rank_next,appendBit,ite_eq_left v]
  have t := sum_mono (Sle.mpr (rank_bound r j)) (Sle.mpr (rank_bound r j))
  change ev (S _) ≤ ev _ at t
  rw [twice_next] at t
  exact Sle.mp (show S (S (ev (rank r j))) ≤ pow (S j) by rw [pow,stretch_s];exact t)

theorem strip_closed (x : Real M) (n : N M) : EffectivelyClosed x (Strip n) := by
  have e : Strip n = fun z => ∀ _ : N M, Strip n z :=
    funext fun _ => propext ⟨fun h _ => h,fun h => h 0⟩
  rw [e]
  apply compact_checks (G:=fun _ => Strip n) (kon n)
  · intro i r s h a
    unfold Strip
    rw [←rank_agree h]
    exact a
  have p := accessible_rank (x:=x) (sampleAccess ident.left) (kon n)
  exact (Check.lt (kon 0) p).both (Check.lt p.succ (kon (pow n)))
end Triangle
end MartinLR.Recovery
