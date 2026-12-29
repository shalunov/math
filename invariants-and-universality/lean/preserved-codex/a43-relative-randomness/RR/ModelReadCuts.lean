import RR.ModelCoherentCuts
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {R : Real M} {a : Frame M} {T : Tower a} {i j k n p q : N M}

theorem upper_origin (u : Good a R) (h : Edge T R n i k 0) : bit R (lo i) = 1 := by
  apply D.ind (r:=fun n => ∀ k, Edge T R n i k 0 → bit R (lo i) = 1) _ _ _ n k h
  · apply D.allN
    let x := Num.norm (V.last (base M))
    let y := (Num.norm (V.root M)).up
    exact (edgeD y (Num.const _) x (Num.const _)).imp
      ((bitD (RV.const _) (Num.const _)).eq (Num.const _))
  · intro k
    rw [Edge,T.initial,start_upper]
    exact id
  intro n ih k w
  obtain ⟨p,b⟩ := parity k
  exact ih p ((edge_parent u b).1 w)

theorem read_cut (u : Good a R) (T : Tower a) (i : N M) :
    (∃ j, BoundAt (record (points T R)) (Rounding.coordinate (cp i j)) 0 1 0) ↔
    bit R i = 1 := by
  simp only [Rounding.gt_iff (brackets u T),points,lo_cp,hi_cp,stretch_zero]
  constructor
  · rintro ⟨j,n,b⟩
    rcases (cut_spec T R n (cp i j)).1 with c|c
    · rw [c] at b
      exact (nlt (le_of_lt (next (pow n))) b).elim
    simpa only [lo_cp] using upper_origin u c
  intro v
  obtain ⟨j,w⟩ := (u (input M) i).1.mp ((input_iff R i).mpr v)
  have l : ¬Edge T R 0 (cp i j) 0 1 := by
    rw [Edge,T.initial,start_lower,lo_cp,hi_cp]
    exact ((u (input M) i).2 j).1 w
  have e : ¬Edge T R 1 (cp i j) 0 1 := by
    have b := (children T R 0 (cp i j) 0).2.1
    rw [ev0] at b
    exact fun s => l (b.mp s)
  have z := anti (cut_le (.inr ((edge_cover u T 1 (cp i j) 0).resolve_right e))) (zle _)
  refine ⟨j,1,?_⟩
  rw [z,show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero,ps,p0]
  exact next _

def readOp (M : Model.{u}) : Op M :=
  ⟨fun z => z = z,fun z => only (compareAt (Rounding.coordinate z) 0 1 0),
    Check.eq ident ident,onlyPC (comparePC (Rounding.coordinatePC ident) (kon 0) (kon 1) (kon 0))⟩

theorem read_below (u : Good a R) (T : Tower a) : Below R (record (points T R)) := by
  refine ⟨readOp M,?_⟩
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,listed,← read_cut u T]
  simp only [readOp,Hits,Fires,true_and,only_spec,BoundAt]

end RR.Internal.Representation
