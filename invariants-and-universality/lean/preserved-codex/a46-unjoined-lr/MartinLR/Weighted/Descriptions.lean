import MartinLR.Weighted.Candidates
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}

open Shift
variable {e f : Fn M}
theorem productPC (u : Computes o a) (v : Computes o b) :
    Computes o (fun i => times (a i) (b i)) :=
  sigmaPC (F:=fun i _ => b i) u (v.ap ident.left)

theorem halfPC (r : Computes o a) (l : Computes o b) (j : Computes o c)
    (k : Computes o d) (g : Computes o e) (v : Computes o f) :
    Check o (fun i => aboveHalf (look (a i)) (b i) (c i) (d i) (e i) (f i)) := by
  have p : Computes o (fun i => score (look (a i)) (b i) (c i) (d i) (f i)) := by
    apply sigmaPC (F:=fun i m => entry (look (a i)) (b i) (c i) m (f i)) k
    have z : Check o (fun i => top (b (lo i)) (c (lo i)) (hi i) (f (lo i))) :=
      (levelPC (l.ap ident.left) (v.ap ident.left)).both
        (Check.le (ident.right.look (v.ap ident.left)) (j.ap ident.left))
    exact productPC ((r.ap ident.left).look ident.right) (z.choose (kon _) (kon _))
  exact (levelPC l v).both (Check.lt (stretchPC (kon 1) g) (p.add p))

theorem candidatePC (r : Computes o a) (l : Computes o b) (j : Computes o c)
    (k : Computes o d) (g : Computes o e) (v : Computes o f) :
    Check o (fun i => candidate (look (a i)) (b i) (c i) (d i) (e i) (f i)) := by
  have s : Check o (fun i => smallList (look (a i)) (b i) (c i) (d i) (e i)) :=
    Check.le (tallyPC (T:=fun i => aboveHalf (look (a i)) (b i) (c i) (d i) (e i))
      (halfPC (r.ap ident.left) (l.ap ident.left) (j.ap ident.left)
        (k.ap ident.left) (g.ap ident.left) ident.right) (lastWordPC l).succ)
      (productPC (kon _) j)
  have t := s.both (halfPC r l j k g v)
  have q := Check.eq j (stretchPC (kon 1) l)
  apply (levelPC l v).both
  apply (q.neg.both t.neg).neg.congr
  exact fun _ => ⟨fun z => or_iff_not_imp_left.mpr (fun x => not_not.mp (fun y => z ⟨x,y⟩)),
    fun a b => a.elim b.1 b.2⟩

def description (a n j k d : N M) := IU823FO.tab (alphabet n)
    (fun w => if candidate (look a) n j k d w then 1 else 0)

/-- A single oracle computes the entire bit table, from the dyadic
ordering weights, common precision, length and cutoff. -/
theorem descriptionPC (r : Computes o a) (l : Computes o b) (j : Computes o c)
    (k : Computes o d) (g : Computes o e) :
    Computes o (fun i => description (a i) (b i) (c i) (d i) (e i)) :=
  Computes.tab (r:=fun i w => if candidate (look (a i)) (b i) (c i) (d i) (e i) w then 1 else 0)
    (lastWordPC l).succ ((candidatePC (r.ap ident.left) (l.ap ident.left) (j.ap ident.left)
      (k.ap ident.left) (g.ap ident.left) ident.right).choose (kon _) (kon _))

theorem read_description (a n j k d w : N M) (u : Level n w) :
    look (description a n j k d) w = 1 ↔ candidate (look a) n j k d w := by
  have p := candidatePC (o:=Null M) (kon a) (kon n) (kon j) (kon k) (kon d) ident
  rw [description,alphabet,look_tab (p.choose (kon 1) (kon 0)).1 (ltS.mpr (level_le _ _ u))]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (Ne.symm nz) (by assumption)
end MartinLR.Weighted
