import IU11121RowsScaleNames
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

def ScaleRow (V : ZFCModel.{0}) (φ ψ : Formula) : GroundRelation V :=
  fun z i t => ∃ c e a b x y, V.atPair (z 1) i c ∧ V.atPair (z 2) i e ∧
    V.atPair (z 3) i a ∧ V.atPair (z 4) i b ∧ t = V.ordered x y ∧
    (V.mem i (z 0) → NamesScale V φ c e a b x y) ∧
    (¬ V.mem i (z 0) → NamesScale V ψ c e a b x y)

theorem scaleRowD (V : ZFCModel.{0}) (φ ψ : Formula) :
    InternallyCodedRelation V (ScaleRow V φ ψ) := by
  intro ι i t
  unfold ScaleRow
  repeat' first | apply namesScaleD | apply D.atPair | apply D.neg | apply D.imp |
    apply D.atom | apply D.both | apply D.some | apply D.orderedEq

structure ScaleBook (d : MeasuredIteration V Z J) where
  conditions : V.obj
  edges : V.obj
  carriers : V.obj
  relations : V.obj
  table : StageTable V d.stages J conditions edges carriers relations
  scales : V.obj
  bound : V.obj
  mapped : V.Map scales J bound
  complete : ∀ i, V.mem i J → ∃ x y, V.atPair scales i (V.ordered x y)
  correct : ∀ i (mi : V.mem i J) x y, V.atPair scales i (V.ordered x y) →
    StageCalibration (table.code i mi) (Forcing.kind V.toSets Z i)
      (d.stages i).carrier (d.stages i).relation x y

theorem calibration_table [Countable V.obj] (d : MeasuredIteration V Z J) :
    Nonempty (ScaleBook d) := by
  obtain ⟨_,mh⟩ := d.run.1
  obtain ⟨C,E,A,R,cols⟩ := record_columns mh d.run.records
  obtain ⟨tab⟩ := columns_table d.run.records d.read cols
  obtain ⟨φ,fr⟩ := UniversalCode.calibration .random 2 3 1 0
  obtain ⟨ψ,fs⟩ := UniversalCode.calibration .star 2 3 1 0
  let e := push Z (push C (push E (push A (V.env R))))
  obtain ⟨B,f,mf,rule⟩ := witness_function (A:=J) (scaleRowD V φ ψ) e (by
    intro i mi
    obtain ⟨P,x,y,h⟩ := choose_scales d mi
    have h' := h.change P (tab.code _ mi)
    refine ⟨V.ordered x y,_,_,_,_,x,y,(tab.conditions i mi _).mpr rfl,
      (tab.edges i mi _).mpr rfl,(tab.carrier i mi _).mpr rfl,(tab.relation i mi _).mpr rfl,
      rfl,?_,?_⟩
    · intro m
      rw [show Forcing.kind V.toSets Z i = .random from ite_eq_left m] at h'
      exact (names_scale_iff _ (κ:=.random) fr).mpr h'
    intro m
    rw [show Forcing.kind V.toSets Z i = .star from ite_eq_right m] at h'
    exact (names_scale_iff _ (κ:=.star) fs).mpr h')
  refine ⟨C,E,A,R,tab,f,B,mf,?_,?_⟩
  · intro i mi
    obtain ⟨_,_,_,_,x,y,_,_,_,_,eq,_⟩ := rule _ mi
    exact ⟨x,y,eq ▸ (mf.2 _ mi).2⟩
  intro i mi x y h
  obtain ⟨c,w,a,b,u,v,mc,mw,ma,mb,eq,r,s⟩ := rule _ mi
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) ((map_at mf h).symm.trans eq)
  rw [(tab.conditions i mi c).mp mc,(tab.edges i mi w).mp mw,
    (tab.carrier i mi a).mp ma,(tab.relation i mi b).mp mb] at r s
  unfold Forcing.kind
  split
  · next m => exact (names_scale_iff _ (κ:=.random) fr).mp (r m)
  next m => exact (names_scale_iff _ (κ:=.star) fs).mp (s m)

end
end IU11121.Spectra.FreshRows
