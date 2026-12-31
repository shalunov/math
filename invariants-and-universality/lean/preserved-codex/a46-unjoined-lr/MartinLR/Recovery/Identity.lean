import MartinLR.Recovery.Applications
import FirstJump.Internal.Shifted.Raise
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}} {F : Real M → M.obj}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600

open FirstJump Signed Hidden


open Computes IU8114.Oracle Listing.Lottery.Shift
variable {x y z w U W : Real M} {i : N M}

theorem shifted_stream {f : Fn M} (a : Computes (bit x) f) (e : Enumerates f U) :
    ∃ V, UniformOpen x V ∧ ∀ n, OpenAt V n = OpenAt U (S n) := by
  have b : Computes (bit x) (fun i => f (cp (S (lo i)) (hi i))) :=
    a.ap (ident.left.succ.pair ident.right)
  obtain ⟨V,v⟩ := represents b.1
  refine ⟨V,⟨_,b,v⟩,fun n => funext fun t => propext ?_⟩
  unfold OpenAt
  apply exists_congr
  intro w
  rw [v n w,e (S n) w]
  simp only [lo_cp,hi_cp]

theorem lower_program (x : Real M) (i : N M) :
    ∃ V, UniformOpen x V ∧ ∀ n, OpenAt V n = FirstJump.Internal.Shifted.level x i (S n) := by
  have b := paddedPC x (cp 0 i)
  obtain ⟨U,v⟩ := represents b.1
  obtain ⟨V,t,d⟩ := shifted_stream b v
  refine ⟨V,t,fun n => ?_⟩
  rw [d]
  funext s
  rw [covered,FirstJump.Internal.Shifted.level,seen_iff]
  exact propext (exists_congr fun _ => padded_stage v _ _ _)

theorem tests_strict (a : FirstJump.Internal.Shifted.TwoTests x w z i) (e : MartinLof y z) :
    ¬ TLe x y := by
  intro h
  obtain ⟨V,⟨f,u,b⟩,t⟩ := lower_program x (lo i)
  have p : Budget V := by
    intro n k
    apply clopen_price (stageR V n k) (stageL V n k)
    have c := (a (S n)).2
    apply (c.2.either (c.1 (S (S n)))).sub
    intro r v
    have g := stage_open r v
    rw [t] at g
    exact or_iff_not_imp_left.mpr fun l j => l (j g)
  obtain ⟨n,k⟩ := e f V (Computes.trans h u) b p
  rw [t] at k
  exact k (a _).1

theorem witness_strict {o : AddressOrder M} (a : MarkAt (Blocks LexLE o.Lex) y z)
    (e : Witness F y z (evenPart z)) : F y ≠ degree y := by
  intro l
  obtain ⟨x,w,i,q,_,t⟩ := e
  have b : MartinLof y (evenPart z) := by
    obtain ⟨u,r,rfl⟩ := join_surj z
    rw [even_join]
    exact (vanLambalgen.mp a.1).1
  exact tests_strict t b ((degree_eq _ _).mp (q.symm.trans l)).1

end MartinLR.Recovery
