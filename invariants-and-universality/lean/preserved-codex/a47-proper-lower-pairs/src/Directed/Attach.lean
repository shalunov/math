import Directed.Sequence
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Design
variable {d : Design M} {I D₀ G₀ E₀ : M.obj} {F : Obs M} {O : Real M}

def Placed (d : Design M) (I : M.obj) (R Z : Real M) (i : N M) (G₀ : M.obj) :=
  ∀ k, entry M G₀ k = d.position (d.batch I R Z i) k

def Attached (Q O : Real M) (I D₀ : M.obj) (i : N M) (G₀ E₀ : M.obj) :=
  (∀ k, familyRow Q (entry M I i) (rowMask M D₀ i k) (entry M G₀ k) (entry M E₀ k)) ∧
  exactPairs (M:=M) G₀ E₀ ∧
  (∀ k l s t, k ≠ l → degree (join (memberAt (entry M E₀ k) s) (memberAt (entry M E₀ l) t))
    = degree O) ∧
  ∀ k s t, decoder (memberAt (entry M E₀ k) s) (memberAt (entry M E₀ k) t) = none

theorem attach (ad : AD M) (h : High J P C) (p : TLe C B)
    (q : inFiber J B (join P R) T (entry M I i))
    (v : Plans J Q I D₀ n) (a : i < n)
    (w : d.Good J F R (d.batch I R Z i)) (u : d.Prepared Q I D₀ R Z i) :
    ∃ G₀ E₀, d.Placed I R Z i G₀ ∧ Attached Q (join T (Program.readout Z d.bits)) I D₀ i G₀ E₀ := by
  obtain ⟨G₀,e⟩ := position_code ad d (d.batch I R Z i)
  have c k : Inverse.ready Q (entry M I i) (rowMask M D₀ i k) (entry M G₀ k) := by
    rw [e]
    exact u.every k
  have b k : inFiber J B (join P R) (join T (Program.readout Z d.bits)) (entry M G₀ k) := by
    rw [e]
    exact w.position_fiber h p q k
  have m k l (x : k ≠ l) : degree (join (entry M G₀ k) (entry M G₀ l)) =
      degree (join T (Program.readout Z d.bits)) := by
    rw [e,e]
    exact ((Classical.choice w.1).position_join w.2.1 x).trans
      (tuple_upper w.2.1 w.2.2.1 (h.1.trans (p.trans q.1)) q.2.2)
  obtain ⟨E₀,g⟩ := attach_rows ad (v i a) c b m
  exact ⟨G₀,E₀,e,g⟩

def retainedPos (d : Design M) (I : M.obj) (R Z : Real M) (i t : N M) :=
  if lo t = 0 then ev (d.slot I R Z i 0 (hi t)) else S (ev (d.slot I R Z i 1 (hi t)))

theorem Placed.retained (p : d.Placed I R Z i G₀) (t : N M) :
    entry M G₀ (d.retainedPos I R Z i t) = d.retained I R Z i t := by
  rw [p,retainedPos,Design.retained]
  split
  · rw [even_position,saved_left]
  rw [odd_position,saved_right]

theorem Placed.original (p : d.Placed I R Z i G₀) (k l : N M) :
    entry M G₀ (ev (d.slot I R Z i 0 k)) = d.saved I R Z i 0 k ∧
    entry M G₀ (S (ev (d.slot I R Z i 1 l))) = d.saved I R Z i 1 l := by
  rw [p,p,even_position,odd_position,saved_left,saved_right]
  exact ⟨rfl,rfl⟩

theorem opposite (k l : N M) : ev k ≠ S (ev l) := by
  intro e
  have h := congrArg (fun i => hi (div2 i)) e
  simp only [div_even,div_odd,hi_cp] at h
  exact nz h.symm

end Design

end Directed
