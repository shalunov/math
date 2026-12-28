import IU11121RowsSupportUnion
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

def LowerRow (V : ZFCModel.{0}) (φ : Formula) : GroundRelation V :=
  fun z i n => ∃ H S c e a b U F,
    V.atPair (z 0) i (stageRecord V H S c e a b) ∧ FamilyColumn V (z 1) i U ∧
    V.Product U c F ∧ ChosenBound V φ c e a b F n

theorem lowerRowD (V : ZFCModel.{0}) (φ : Formula) :
    InternallyCodedRelation V (LowerRow V φ) := by
  intro ι i n
  unfold LowerRow FamilyColumn
  repeat' first | apply chosenBoundD | apply recordPairD | apply D.product |
    apply D.atPair | apply D.some | apply D.every | apply D.both | apply D.iff | apply D.atom

theorem lower_row [Countable V.obj] (d : MeasuredIteration V Z J)
    (code : PickFormula φ) (F : V.obj) (mi : V.mem i J) :
    ∃ n, LowerRow V φ (push d.history (V.env F)) i n := by
  obtain ⟨H,S,c,e,a,b,row⟩ := d.run.records _ mi
  obtain ⟨P,read⟩ := d.read _ mi
  obtain ⟨rfl,rfl,rfl,rfl⟩ := read _ _ _ _ _ _ row
  obtain ⟨U,hU⟩ := family_column V F i
  obtain ⟨X,hX⟩ := V.cartesian U P.carrier
  obtain ⟨n,h⟩ := choose_bound P (fun _ g => d.generic_top mi g) code
    (d.stages i).carrier (d.stages i).relation X
  exact ⟨n,H,S,_,_,_,_,U,X,row,hU,hX,h⟩

theorem family_name (P : Presentation O) (g : Generic O G₀)
    (fc : FamilyColumn V F i U) (pr : V.Product U P.carrier X) (z : g.Domain) :
    g.mem z (g.name X) ↔ ∃ p x, V.mem p F ∧ V.atPair p i x ∧ g.name x = z := by
  rw [g.members]
  constructor
  · rintro ⟨x,q,_,m,rfl⟩
    obtain ⟨p,mp,h⟩ := (fc x).mp ((product_entry pr _ _).mp m).1
    exact ⟨p,x,mp,h,rfl⟩
  rintro ⟨p,x,mp,h,rfl⟩
  obtain ⟨q,mq⟩ := g.nonempty
  exact ⟨x,q,mq,(product_entry pr _ _).mpr
    ⟨(fc _).mpr ⟨p,mp,h⟩,(P.valid _).mpr (g.valid _ mq)⟩,rfl⟩

end
end IU11121.Spectra.FreshRows
