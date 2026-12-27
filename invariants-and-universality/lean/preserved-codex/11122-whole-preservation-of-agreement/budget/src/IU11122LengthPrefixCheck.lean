import IU11122LengthTransport

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

theorem length_step_rational (len : LengthGraph V J h) (mp : V.Map p V.omega J)
    (tot : Totals V h p s) (mn : V.mem n V.omega) :
    SplitSum V (V.app s n) (V.app h (V.app p n)) (V.app s (V.succ n)) := by
  obtain ⟨_,ms⟩ := tot.1
  let test := fun n => ∃ x, V.atPair s n x ∧ SplitSum V x V.empty x
  have read (i) (mi : V.mem i V.omega) :
      test i ↔ SplitSum V (V.app s i) V.empty (V.app s i) := by
    constructor
    · rintro ⟨x,e,h⟩
      rw [map_at ms e]
      exact h
    exact fun h => ⟨_,(ms.2 _ mi).2,h⟩
  have ind := V.induct (push s (V.env V.empty)) (fun z =>
    ∃ x, V.atPair (z 1) (z 0) x ∧ SplitSum V x (z 2) x) (by
      repeat' first | apply dSplitSum | apply D.atPair | apply D.some | apply D.both)
  have alln : ∀ i, V.mem i V.omega → test i := by
    apply ind
    · apply (read _ V.laws.infinity.1.1).mpr
      rw [tot.2.1]
      exact split_initial
    intro i mi ih
    have sn := V.laws.infinity.1.2 _ mi
    have c := (tot.2.2 _ sn).1
    have ad := (tot.2.2 _ mi).2
    obtain ⟨_,_,hd,wt⟩ := length_rational len (mp.2 _ mi).1
    exact (read _ sn).mpr (split_more ((read _ mi).mp ih) wt hd c c ad ad)
  obtain ⟨i,_,b,hb,x,_,_⟩ := (read _ mn).mp (alln _ mn)
  obtain ⟨j,d,hd,z⟩ := length_rational len (mp.2 _ mn).1
  have y := (weight_scale hd hb).mpr z
  rw [mul_comm d b] at y
  have wx := (weight_scale hb hd).mpr x
  exact ⟨_,_,_,times_pos hb hd,wx,y,weight_sum_determined (times_pos hb hd) wx y
    (tot.2.2 _ (V.laws.infinity.1.2 _ mn)).1 (tot.2.2 _ mn).2⟩

theorem split_charge (a : SplitSum V x y z) :
    Cut V.toSets x ∧ Add V.toSets x y z := by
  obtain ⟨_,_,_,hd,u,v,w⟩ := a
  exact ⟨weight_cut hd u,weight_add hd u v w⟩

variable {ord : Forcing.Order V.toSets} (P : Presentation ord) {G₀ : Set V.obj}
    (gen : Generic ord G₀)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem check_length_totals {J' h' : (𝓔).obj}
    (cat' : OpenCatalog 𝓔 J') (len' : LengthGraph 𝓔 J' h')
    (len : LengthGraph V J h) (mp : V.Map p V.omega J)
    (tot : Totals V h p s) : Totals 𝓔 h' (ι p) (ι s) := by
  obtain ⟨_,ms⟩ := tot.1
  refine ⟨⟨_,check_map P gen ms⟩,?_,?_⟩
  · change (𝓔).app (ι s) (ι V.empty) = ι V.empty
    rw [check_app P gen ms V.laws.infinity.1.1,tot.2.1]
  intro i mi
  obtain ⟨n,mn,rfl⟩ := (old_members P gen V.omega i).mp mi
  have e : (𝓔).succ (ι n) = ι (V.succ n) := (old_succ P gen n).symm
  rw [e,check_app P gen ms mn,check_app P gen ms (V.laws.infinity.1.2 _ mn),
    check_app P gen mp mn,check_length_value P gen cat' len' (len.2 _ (mp.2 _ mn).1)]
  exact split_charge (carry_split P gen (length_step_rational len mp tot mn))

end
end IU11122
