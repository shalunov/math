import IU11121RowsLabelsFormula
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

def BranchTable (P : Presentation O) (κ : Measured.Kind) (A D v x y q T : V.obj) :=
  ∃ k X F, V.mem k V.omega ∧ V.sub X A ∧ FiniteSet V X ∧ V.Map F X D ∧
    SeparatedStems V X ∧ LocalLabels P κ v x y q T k X F

def TableFormula (V : ZFCModel.{0}) (φ : Formula) (C E A D v x y q T : V.obj) :=
  ∃ k X F, V.mem k V.omega ∧ V.sub X A ∧ FiniteSet V X ∧ V.Map F X D ∧
    SeparatedStems V X ∧ LabelsCode V φ C E v x y q T k X F

theorem table_formula_iff [Countable V.obj] (P : Presentation O) (code : LabelsFormula κ φ)
    (hv : O.valid v) :
    TableFormula V φ P.carrier P.edges A D v x y q T ↔ BranchTable P κ A D v x y q T := by
  unfold TableFormula BranchTable
  simp only [labels_code_iff P code hv]

theorem tableFormulaD (V : ZFCModel.{0}) (φ : Formula) (C E A D v x y q T : Nat) :
    V.D (fun z => TableFormula V φ (z C) (z E) (z A) (z D) (z v) (z x) (z y) (z q) (z T)) := by
  unfold TableFormula SeparatedStems StemClash FiniteSet
  repeat' first | apply labelsCodeD | apply ZFCModel.D.graph | apply ZFCModel.D.atPair |
    apply ZFCModel.D.sub | apply ZFCModel.D.equi | apply ZFCModel.D.atom | apply ZFCModel.D.equal |
    apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.every | apply ZFCModel.D.some |
    apply ZFCModel.D.both | apply liftatom | apply tIndex | apply tOmega

theorem label_density [Countable V.obj] (P : Presentation O)
    (valid : ∀ w, V.mem w D → Supported V J w) (alph : StemAlphabet V A)
    (cal : ∀ G (g : Generic O G), Scale (extension P g).toSets (g.name x) (g.name y))
    (tag : TaggedColumn V P.carrier i D T) (col : ProjectedColumn V D i U)
    (dense : DenseBelow O u B)
    (each : ∀ v, V.mem v B → ∃ S H, V.sub S D ∧ ProjectedColumn V S i H ∧
      LocalRead P κ v x y q H) :
    ∃ R, DenseBelow O u R ∧ ∀ v, V.mem v R → BranchTable P κ A D v x y q T := by
  obtain ⟨φ,code⟩ := UniversalCode.levelLabelsC κ 0 1 2 3 4 5 6
  obtain ⟨R,rr⟩ := V.cut P.carrier (push P.edges (push u (push P.carrier
    (push A (push D (push x (push y (push q (V.env T)))))))))
    (fun z => V.atPair (z 1) (z 0) (z 2) ∧
      TableFormula V φ (z 3) (z 1) (z 4) (z 5) (z 0) (z 6) (z 7) (z 8) (z 9))
    (by apply ZFCModel.D.both;apply ZFCModel.D.atPair;apply tableFormulaD)
  refine ⟨R,⟨fun _ m => (P.edge _ _).mp ((rr _).mp m).2.1,?_⟩,
    fun v m => (table_formula_iff P (κ:=κ) code ((P.valid _).mp ((rr _).mp m).1)).mp
      ((rr _).mp m).2.2⟩
  intro w wu
  obtain ⟨v,mv,vw⟩ := dense.2 _ wu
  obtain ⟨S,H,sub,c,read⟩ := each v mv
  obtain ⟨G,g,gv⟩ := generate O vw.1
  obtain ⟨Y,r,t,⟨l,L,ml,sL,fin,all⟩⟩ := read G g gv
  have rd : TreeReads (extension P g) κ (g.name x) (g.name y) (g.name q) (g.name U) :=
    ⟨Y,r,t,l,L,ml,fun _ m => c.mono col g sub _ (sL _ m),fin,all⟩
  obtain ⟨k,X,F,d,mk,sx,fx,mf,sep,gd,lab⟩ := ground_labels P g valid alph (cal _ g) tag col rd
  obtain ⟨a,_,ad,av⟩ := g.directed _ gd _ gv
  exact ⟨a,(rr _).mpr ⟨(P.valid _).mpr ad.1,(P.edge _ _).mpr ((av.trans vw).trans wu),
    (table_formula_iff P (κ:=κ) code ad.1).mpr
      ⟨k,X,F,mk,sx,fx,mf,sep,fun _ h m => lab _ h (h.weaker _ m _ ad)⟩⟩,av.trans vw⟩

end
end IU11121.Spectra.FreshRows
