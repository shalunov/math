import MartinLR.Recovery.TailTape
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open FirstJump Signed Triangle
open FirstJump.Coding.Internal (Clock vd Later)
variable {E : Real M} {C β τ μ g : Real M → Real M} {f h : Real M} {l e : N M}
variable {Φ : Real M → M.obj} {Y₀ : Real M → Prop} {o : AddressOrder M}

variable {p b d : N M}

open FirstJump.Coding.Internal (GridDef)
open Listing.Lottery.Shift
open FirstJump.Majorants.Internal (Event Live tests baseWord)
variable {R t : Real M} {m q : N M}

open Listing.Lottery.Shift.Energy (patch patch_bit)
variable {L : N M}

theorem patch_conditioned (w : N M) (s : Real M) :
    patch (lo w) (sample w) s = conditioned w (Exit.tail s (lo w)) := by
  apply Real.by_bit
  intro i
  rw [patch_bit,conditioned_bit]
  split
  · rfl
  rw [Exit.tail_bit,Triangle.fill ((total _ _).resolve_right ‹_›)]

theorem fair_choice (u : Thin Q (FirstJump.Internal.Shifted.two M))
    (e : AE P) (p : N M) :
    ∃ z, ¬Q z ∧ P (Exit.tail (evenPart z) p) := by
  have v := marginal_thin (tail_thin p (e (S 1)))
  apply Classical.byContradiction
  intro t
  apply not_thin_univ M
  exact (u.either v).sub (fun z _ => or_iff_not_imp_left.mpr fun w b => t ⟨z,w,b⟩)

theorem query_choice {A : Real M → Option (N M)}
    (u : Thin (part false (Triangle.Trial r k A (fun z => ¬Q z)) c) (FirstJump.Internal.Shifted.two M))
    (v : A c = some w) (e : lo w = k) (t : Move (evenPart c) (oddPart c) y r)
    (a : AE P) : ∃ z, P z ∧ Q (join y (conditioned w z)) := by
  obtain ⟨z,b,p⟩ := fair_choice u a (lo w)
  refine ⟨_,p,not_not.mp fun h => b ?_⟩
  change Triangle.Trial r k A _ (join c z)
  simp only [Triangle.Trial,even_join,odd_join]
  exact ⟨w,y,v,t,by rwa [←e,patch_conditioned]⟩

def atCoeff (E : Real M) (β C : Real M → Real M)
    (i n k m L : N M) (x r h c t : Real M) :=
  Accepted E β C (strong (data C i)) x r h i n k m L (join c (evenPart t)) (oddPart t)

theorem coeff_word (a : atCoeff E β C i n k m L x r h c t) :
    ∃ w, Triangle.table m L c = some w ∧ lo w = k := by
  unfold atCoeff Accepted Triangle.reply at a
  simp only [even_join] at a
  exact ⟨_,accept_iff.mpr ⟨a.1,rfl⟩,a.2.1⟩

theorem word_event (a : atCoeff E β C i n k m L x r h c t)
    (v : Triangle.table m L c = some w) (q : Move (evenPart c) (oddPart c) y r) :
    AE fun z => jointLimit E β C i (S n) x c h (join y (conditioned w z)) t := by
  have e : Moves (join c (evenPart t)) y r := by simpa only [Moves,even_join] using q
  have g := a.2.2 y e
  have u : hi (Triangle.reply m L (join c (evenPart t))) = w := by
    rw [Triangle.reply,even_join]
    exact (accept_iff.mp v).2
  simpa only [jointLimit,insert_join,u] using g

end MartinLR.Recovery.Hidden
