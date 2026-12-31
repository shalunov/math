import MartinLR.Transfer.Arrays

/-! Every finite path is the exact projection of a single tape. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

variable {p : Fn M}

def recorded (n : N M) (p : Fn M) (j : N M) :=
  ∃ X, rank X n=digit (pow n) p (lo j) ∧ IU823FO.bit X (hi j)=1

theorem digitD (b : N M) (u : Inside p) (i : Num A I) :
    Num A (fun z => digit b p (I z)) :=
  ((FnV.fixed u).call i.s).cut (timesD ((FnV.fixed u).call i) (Num.const _))

theorem recording (n : N M) (u : Inside p) :
    ∃ R, ∀ j, IU823FO.bit R j=1 ↔ recorded n p j := by
  have d : LocalPred M (recorded n p) := by
    intro Γ A I j
    let x := RV.view (V.last A)
    exact D.exR (((rankD x (Num.const n)).eq (digitD _ u j.up.lo)).and
      ((IU821FO.bitD x j.up.hi).eq (Num.const _)))
  let f := fun i => if recorded n p i then (1:N M) else 0
  have e : Inside f := graph_exists
    (Num.cond (d (Num.norm (V.root M))) (Num.const _) (Num.const _))
  refine ⟨tape f,fun j => ?_⟩
  rw [e.bit_tape]
  by_cases a : recorded n p j <;> simp [f,a,Ne.symm nz]

theorem realize (c : Path (pow n) h w p) :
    ∃ R, (∀ i, i<h → rank (lane i R) n=digit (pow n) p i) ∧ pack n R h=w := by
  obtain ⟨R,a⟩ := recording n c.defined
  have b (i) (l : i<h) : rank (lane i R) n=digit (pow n) p i := by
    obtain ⟨X,e⟩ := all_ticks (c.next i l).1
    refine (rank_agree (X:=lane i R) (Y:=X) (n:=n) ?_).trans e
    intro j g
    have u : IU823FO.bit (lane i R) j=1 ↔ IU823FO.bit X j=1 := by
      rw [lane_bit,a,recorded,lo_cp,hi_cp]
      refine ⟨?_,fun d => ⟨X,e,d⟩⟩
      rintro ⟨Y,v,t⟩
      exact (rank_eq_agree (e.trans v.symm) j g).trans t
    rcases Prediction.two X j with s|s
    · have q := (Prediction.two (lane i R) j).resolve_right
        (fun w => (ne_of_lt one_pos) (s.symm.trans (u.mp w)))
      exact q.trans s.symm
    exact (u.mpr s).trans s.symm
  exact ⟨R,b,(match_path c b (refl _)).trans c.last⟩

theorem represented (v : w<volume (pow n) h) : ∃ R, pack n R h=w := by
  obtain ⟨p,u⟩ := path v
  obtain ⟨R,_,e⟩ := realize u
  exact ⟨R,e⟩

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
