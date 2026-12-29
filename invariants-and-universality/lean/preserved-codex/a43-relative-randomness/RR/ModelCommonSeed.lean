import RR.ModelWindows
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
variable {L K : N M → N M → Real M}

def Matches (c : Coins w) (n k : N M) (X : N M → Real M → Real M)
    (L : N M → N M → Real M) (y : Real M) :=
  ∀ i, i < n → L i (Grid.digit c y) = trim k (X i y)

theorem common_seed (ad : AD M) (u : FamilyD M X) (v : FamilyD M Y) (n k b : N M) :
    ∃ (U : Real M) (d : N M) (c : Coins (pow d)) (L K : N M → N M → Real M),
      c.width = d ∧ LawsD L ∧ LawsD K ∧ Thin (OpenAt U 0) b ∧
      ∀ y, ¬OpenAt U 0 y → Matches c n k X L y ∧ Matches c n k Y K y := by
  let R := fun i e y => e = cp (Cyl (X i y) k) (Cyl (Y i y) k)
  have a : Requests M R :=
    fun i e y => e.eq ((cylD (u i y) (Num.const _)).cp (cylD (v i y) (Num.const _)))
  obtain ⟨U,d,t,h,q⟩ := finite_table ad a b n (fun _ _ _ => ⟨_,rfl⟩)
  obtain ⟨c,f⟩ := coins_at d
  refine ⟨U,d,c,finiteLaw k t c.list lo,finiteLaw k t c.list hi,f,
    finiteLawD _ _ _ (graph_exists (Num.norm (V.root M)).lo),
    finiteLawD _ _ _ (graph_exists (Num.norm (V.root M)).hi),h,?_⟩
  intro y g
  have e (i) (l : i < n) : program d t i y = cp (Cyl (X i y) k) (Cyl (Y i y) k) := q y g i l
  constructor
  · intro i p; rw [law_at,f,e i p,lo_cp,trim_cyl]
  intro i p; rw [law_at,f,e i p,hi_cp,trim_cyl]

def stream (c : Coins m) (X : N M → Real M → Real M) (n t : N M) (y : Real M) :=
  threshold n t (c.draw y) (fun i => X i (lane (S i) y))

def finiteStream (c : Coins m) (p : Coins w) (L : N M → N M → Real M)
    (n t : N M) :=
  Grid.tapeStep c p (fun _ x => x) L n t

theorem threshold_trim {P Q : N M → Real M} (u : RowsD P) (v : RowsD Q)
    (e : ∀ i, i < n → Q i = trim k (P i)) (t j : N M) :
    trim k (threshold n t j P) = trim k (threshold n t j Q) := by
  apply Real.by_mem
  intro z
  rw [←bit_one,←bit_one,trim_bit,trim_bit]
  split
  next a =>
    have b : LocalPred M (fun i => bit (P i) z = 1) :=
      fun i => (bitD (u i) (Num.const _)).eq (Num.const _)
    have c : LocalPred M (fun i => bit (Q i) z = 1) :=
      fun i => (bitD (v i) (Num.const _)).eq (Num.const _)
    have h (i) (l : i < n) : bit (Q i) z = bit (P i) z := by
      rw [e i l,trim_bit,ite_eq_left a]
    have g : votes P n z = votes Q n z :=
      anti (tally_mono b c fun i l => by rw [h i l];exact id)
        (tally_mono c b fun i l => by rw [h i l];exact id)
    rw [threshold_spec u,threshold_spec v,g]
  exact Iff.rfl

theorem stream_matches (c : Coins m) (p : Coins w) (u : FamilyD M X) (l : LawsD L)
    (v : ∀ i, i < n → Matches p n k X L (lane (S i) y)) (t : N M) :
    Agree (stream c X n t y) (finiteStream c p L n t y) k := by
  have d : RowsD (fun i => X i (lane (S i) y)) :=
    fun i => u i (laneD i.s (RV.const _))
  have f : RowsD (fun i => L i (Grid.digit p (lane (S i) y))) :=
    fun i => l i (Grid.digitD p (laneD i.s (RV.const _)))
  have e : trim k (stream c X n t y) = trim k (finiteStream c p L n t y) :=
    threshold_trim d f (fun i h => v i h i h) _ _
  intro i b
  exact ((trim_agree k _ i b).symm.trans
    ((congrArg (fun x => bit x i) e).trans (trim_agree k _ i b)))

end Shift
end Lottery
end Listing
end RR.Internal
