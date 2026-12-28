import IU11121RowsPositiveProgram
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

def SameEventOff (V : ZFCModel.{0}) (A D E : V.obj) :=
  ∀ z, ¬ V.mem z E → (V.mem z A ↔ V.mem z D)

theorem field_error (P : Data V J Z b c g μ) (ma : V.mem A b) (hm : 0 < M) :
    ∃ D E, V.mem D c ∧ V.mem E b ∧ SameEventOff V A D E ∧ cost V μ E M ≤ 11 := by
  rcases below_grid (P.cut ma) hm with e|q
  · exact ⟨_,A,(P.led.1 _).mpr (local_empty V J Z),ma,fun z h => iff_of_false h (V.laws.empty_spec _),
      by unfold cost;rw [e];exact ProductSpace.N.nonneg _⟩
  obtain ⟨D,X,md,l,dx,small⟩ := P.approx_field ma q hm
  have le : cost V μ A M ≤ cost V μ D M := below_max (P.cut (P.field md)) hm l
  have mx := P.diff (P.field md) ma dx
  obtain ⟨S,cap⟩ := intersection V.laws D A
  obtain ⟨Y,dy⟩ := difference V.laws A D
  have ms := P.cap (P.field md) ma cap
  have my := P.diff ma (P.field md) dy
  have upper := (sum_grid (P.cut ms) (P.cut mx) (P.cut (P.field md))
    (P.additive ms mx (fun z m k => ((dx _).mp k).2 ((cap _).mp m).2)
      (pieces_union cap dx)) hm).2
  have cap' : Intersection V.toSets A D S :=
    fun z => (cap z).trans and_comm
  have lower := (sum_grid (P.cut ms) (P.cut my) (P.cut ma)
    (P.additive ms my (fun z m k => ((dy _).mp k).2 ((cap _).mp m).1)
      (pieces_union cap' dy)) hm).1
  have y6 : cost V μ Y M ≤ 6 := by
    apply le_of_add_le_add_left (a:=cost V μ S M)
    calc
      _ ≤ cost V μ A M + 1 := lower
      _ ≤ cost V μ D M + 1 := add_le_add_left le _
      _ ≤ cost V μ S M + cost V μ X M + 2 + 1 := add_le_add_left upper _
      _ ≤ cost V μ S M + (1+1+1) + 2 + 1 := add_le_add_left
        (add_le_add_left (add_le_add_right small _) _) _
      _ = _ := by ring
  obtain ⟨E,u⟩ := union_set V X Y
  refine ⟨D,E,md,P.cup mx my u,?_,?_⟩
  · intro z h
    exact ⟨fun m => Classical.byContradiction fun k => h ((u _).mpr (.inr ((dy _).mpr ⟨m,k⟩))),
      fun m => Classical.byContradiction fun k => h ((u _).mpr (.inl ((dx _).mpr ⟨m,k⟩)))⟩
  have hi := (sum_grid (P.cut mx) (P.cut my) (P.cut (P.cup mx my u))
    (P.additive mx my (fun z m k => ((dx _).mp m).2 ((dy _).mp k).1) u) hm).2
  exact hi.trans ((add_le_add_left (add_le_add small y6) 2).trans (by ring_nf; exact le_rfl))

theorem small_field_error (P : Data V J Z b c g μ) (ma : V.mem A b) (hm : 0 < M) :
    ∃ D E, V.mem D c ∧ V.mem E b ∧ SameEventOff V A D E ∧ IU11122.Small V μ E M.val := by
  have h13 : 0 < (13:Iℕ V) := by simpa only [show (13:Iℕ V) = 12+1 by ring] using next_pos (12:Iℕ V)
  have h := mul_pos h13 hm
  obtain ⟨D,E,md,me,a,bd⟩ := field_error P ma h
  refine ⟨D,E,md,me,a,?_⟩
  intro bad
  have l := fraction_bound (A:=1) (P.cut me) hm h bad
  rw [one_mul] at l
  have lt : cost V μ E (13*M) + 1 < 13 := by
    calc
      _ ≤ (11:Iℕ V)+1 := add_le_add_left bd _
      _ < 11+1+1 := plus_incr _ ProductSpace.N.one_pos
      _ = _ := by ring
  exact (mul_lt_mul_of_pos_right lt hm).not_ge l

end
end IU11121.Spectra.FreshRows
