import IU11121RowsExpandedTable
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

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

def TableAt (V : ZFCModel.{0}) (φ : Formula) (C E A D L Y i x y q T f t : V.obj) :=
  V.mem f L ∧ ∃ w v k B, V.atPair Y f w ∧ Forcing.Prefix V.toSets w i v ∧
    V.mem k V.omega ∧ V.sub B A ∧ FiniteSet V B ∧ V.Map t B D ∧ SeparatedStems V B ∧
      LabelsCode V φ C E v x y q T k B t

theorem tableAtD (V : ZFCModel.{0}) (φ : Formula) (C E A D L Y i x y q T f t : Nat) :
    V.D (fun z => TableAt V φ (z C) (z E) (z A) (z D) (z L) (z Y)
      (z i) (z x) (z y) (z q) (z T) (z f) (z t)) := by
  unfold TableAt SeparatedStems StemClash FiniteSet
  repeat' first | apply labelsCodeD | apply prefixD | apply ZFCModel.D.graph |
    apply ZFCModel.D.atPair | apply ZFCModel.D.sub | apply ZFCModel.D.equi |
    apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.neg |
    apply ZFCModel.D.imp | apply ZFCModel.D.every | apply ZFCModel.D.some |
    apply ZFCModel.D.both | apply liftatom | apply tIndex | apply tOmega

def SelectedTables (P : Presentation O) (κ : Measured.Kind) (D L Y i x y q T U : V.obj) :=
  ∀ f, V.mem f L → ∀ w v, V.atPair Y f w → Forcing.Prefix V.toSets w i v →
    ∃ k B, V.Map (V.app U f) B D ∧ LocalLabels P κ v x y q T k B (V.app U f)

theorem select_tables [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (P : Presentation (d.stages i).forcing)
    (tab : Patterns V A F X L Y) (valX : ∀ w, V.mem w X → d.order.valid w)
    (tables : ∀ w, V.mem w X → ∀ v, Forcing.Prefix V.toSets w i v →
      BranchTable P κ A D v x y q T) :
    ∃ U, BranchFamily V A D L U ∧ SelectedTables P κ D L Y i x y q T U := by
  obtain ⟨φ,c⟩ := UniversalCode.levelLabelsC κ 0 1 2 3 4 5 6
  obtain ⟨H,prod⟩ := V.cartesian A D
  obtain ⟨R,rr⟩ := V.relate L (V.power H) (push P.carrier (push P.edges
    (push A (push D (push L (push Y (push i (push x (push y (push q (V.env T)))))))))))
    (fun z => TableAt V φ (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8)
      (z 9) (z 10) (z 11) (z 12) (z 0) (z 1)) (by apply tableAtD)
  obtain ⟨U,m,h⟩ := select rr (by
    intro f mf
    obtain ⟨mw,fw⟩ := tab.2.2.1.2 _ mf
    obtain ⟨v,pv⟩ := prefix_exists V (V.app Y f) i
    obtain ⟨k,B,t,mk,sb,fb,mt,sep,lab⟩ := tables _ mw _ pv
    refine ⟨t,(V.laws.power_spec _ _).mpr ?_,mf,_,v,k,B,fw,pv,mk,sb,fb,mt,sep,?_⟩
    · intro z mz
      obtain ⟨b,mb,e⟩ := mt.1 _ mz
      exact (prod _).mpr ⟨b,_,sb _ mb,(mt.2 _ mb).1,e⟩
    exact (labels_code_iff P (κ:=κ) c (valid_prefix (valX _ mw).1 mi pv).1).mpr lab)
  refine ⟨U,⟨⟨_,m⟩,?_⟩,?_⟩
  · intro f mf
    obtain ⟨_,_,_,_,B,_,_,_,sub,fin,mt,sep,_⟩ := h _ mf
    exact ⟨B,sub,fin,mt,sep⟩
  intro f mf w v fw pv
  obtain ⟨_,a,b,k,B,t,pr,_,_,_,mt,_,code⟩ := h _ mf
  obtain rfl := (map_at tab.2.2.1 fw).symm.trans (map_at tab.2.2.1 t)
  obtain rfl := unique_prefix V.laws pv pr
  have hv := (valid_prefix (valX _ (pair_domain tab.2.2.1 fw).2).1 mi pv).1
  exact ⟨k,B,mt,(labels_code_iff P (κ:=κ) c hv).mp code⟩

end
end IU11121.Spectra.FreshRows
