import IU11121RowsPortions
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


def CellSeen (V : ZFCModel.{0}) (h J x : V.obj) :=
  ∃ y A, V.atPair h x y ∧ V.mem A J ∧ V.atPair A x y

def RawMatch (V : ZFCModel.{0}) (b μ d ν r s h J : V.obj) :=
  ∃ t u, V.mem t d ∧ V.mem u b ∧ Portion V r J t ∧
    (∀ x, V.mem x u ↔ V.mem x s ∧ CellSeen V h J x) ∧
    ∃ z, V.atPair μ u z ∧ V.atPair ν t z

def RawAllocation (V : ZFCModel.{0}) (i b μ y c d f ν D o : V.obj) :=
  ∀ r, V.mem r b → ∃ s h, V.mem s b ∧ V.sub s r ∧ PartRaw V i b μ y c f h s o ∧
    (∀ x, V.mem x s → CellSeen V h D x) ∧ ∀ J, V.sub J D → RawMatch V b μ d ν r s h J

theorem dMatch (V : ZFCModel.{0}) (b μ d ν r s h J : ℕ) :
    V.D (fun z => RawMatch V (z b) (z μ) (z d) (z ν) (z r) (z s) (z h) (z J)) := by
  unfold RawMatch Portion RowIn SomeCell CellSeen
  sets16410

theorem dAllocation (V : ZFCModel.{0}) (i b μ y c d f ν D₀ o : ℕ) :
    V.D (fun z => RawAllocation V (z i) (z b) (z μ) (z y) (z c) (z d) (z f) (z ν) (z D₀) (z o)) := by
  unfold RawAllocation CellSeen
  repeat' first | apply dPartRaw | apply dMatch | apply D.sub | apply D.atPair | apply D.atom | apply D.every | apply D.imp | apply D.both | apply D.some

theorem cell_seen_iff (mh : V.Map h i y) (mx : V.mem x i) :
    CellSeen V h J x ↔ SomeCell V J (V.ordered x (V.app h x)) := by
  constructor
  · rintro ⟨z,t,hz,mt,hit⟩
    rw [map_at mh hz]
    exact ⟨t,mt,hit⟩
  rintro ⟨t,mt,hit⟩
  exact ⟨_,_,(mh.2 _ mx).2,mt,hit⟩

theorem raw_match_iff (pr : Probability V.toSets i b μ) (joint : Probability V.toSets p d ν)
    (ms : V.mem s b) (mh : V.Map h i y) :
    RawMatch V b μ d ν r s h J ↔ ExactPortion V b μ d ν r s h J := by
  have mm := (probability_charge pr).1
  have mn := (probability_charge joint).1
  unfold RawMatch ExactPortion GraphPortion
  refine exists_congr fun t => exists_congr fun u => and_congr_right fun mt =>
    and_congr_right fun mu => and_congr_right fun _ => and_congr ?_ ?_
  · exact forall_congr' fun _ => iff_congr Iff.rfl
      (and_congr_right fun m => cell_seen_iff mh (event_subset pr.1 ms _ m))
  rw [← show (qty V μ u).val = (qty V ν t).val ↔ qty V μ u = qty V ν t from
    ⟨amount_eq,congrArg Amount.val⟩,qty_val mm mu,qty_val mn mt]
  exact ⟨fun ⟨_,a,z⟩ => (map_at mm a).trans (map_at mn z).symm,
    fun e => ⟨_,(mm.2 _ mu).2,e.symm ▸ (mn.2 _ mt).2⟩⟩

theorem allocation_iff (pr : Probability V.toSets i b μ) (joint : Probability V.toSets p d ν)
    (mf : V.Map f i y) :
    RawAllocation V i b μ y c d f ν D V.empty ↔ Allocated V i b μ y c d f ν D := by
  unfold RawAllocation Allocated Allocation
  refine forall_congr' fun r => imp_congr_right fun _ => exists_congr fun s =>
    exists_congr fun h => and_congr_right fun ms => and_congr_right fun _ => ?_
  rw [part_iff pr mf]
  refine and_congr_right fun ph => and_congr ?_ ?_
  · exact forall_congr' fun _ => imp_congr_right fun m =>
      cell_seen_iff ph.1.1 (event_subset pr.1 ms _ m)
  exact forall_congr' fun _ => imp_congr_right fun _ => raw_match_iff pr joint ms ph.1.1

end
end IU11121.Spectra.FreshRows
