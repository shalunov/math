import IU11121RowsLayerHit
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

def YesPatterns (V : ZFCModel.{0}) (c e x a i L Y T : V.obj) :=
  ∀ f, V.mem f T ↔ V.mem f L ∧ ∃ w b, V.atPair Y f w ∧ Forcing.Prefix V.toSets w i b ∧
    BitTrue V c e x a b

theorem yesPatternsD (V : ZFCModel.{0}) (c e x a i L Y T : Nat) :
    V.D (fun z => YesPatterns V (z c) (z e) (z x) (z a) (z i) (z L) (z Y) (z T)) := by
  unfold YesPatterns
  repeat' first | apply bitTrueD | apply prefixD | apply D.atPair | apply D.atom |
    apply D.every | apply D.iff | apply D.both | apply D.some

theorem yes_patterns (V : ZFCModel.{0}) (c e x a i L Y : V.obj) :
    ∃ T, YesPatterns V c e x a i L Y T := by
  exact V.cut L (push c (push e (push x (push a (push i (V.env Y))))))
    (fun z => ∃ w b, V.atPair (z 6) (z 0) w ∧ Forcing.Prefix V.toSets w (z 5) b ∧
      BitTrue V (z 1) (z 2) (z 3) (z 4) b)
    (by repeat' first | apply bitTrueD | apply prefixD | apply D.atPair | apply D.some | apply D.both)

def Observed (d : MeasuredIteration V Z J) (book : ScaleBook d) (G : Set V.obj) (T : V.obj) :=
  ∃ t f, t ∈ G ∧ V.mem f T ∧ Shows d book t f

def ReadsCell (d : MeasuredIteration V Z J) (book : ScaleBook d) (q p i x T : V.obj) :=
  ∀ (mi : V.mem i J) u, Forcing.Prefix V.toSets q i u →
    ∀ G (g : Generic (d.stages i).forcing G), u ∈ G →
      (g.mem (check (book.table.code i mi) g x) (g.name (V.app p i)) ↔ Observed d book G T)

theorem read_cell [Countable V.obj] (mi : V.mem i J)
    (pat : Patterns V A S H L Y) (pr : Forcing.Prefix V.toSets q i u)
    (read : PatternPrefix D₀ book i u L Y)
    (hd : CellDemand V book.conditions book.edges D₀.presentation.edges f p n i H)
    (hp : D₀.order.valid p) (key : QueryAt V f n x)
    (yes : YesPatterns V (book.table.code i mi).carrier (book.table.code i mi).edges
      x (V.app p i) i L Y T) : ReadsCell D₀ book q p i x T := by
  intro _ v pv G gen gu
  obtain rfl := unique_prefix V.laws pr pv
  constructor
  · intro m
    obtain ⟨t,k,w,b,gt,mk,kw,h,pb,gb⟩ := read.hit mi gen gu
    obtain ⟨_,fix⟩ := CellDemand.read (book:=book) hd key mi hp
      (pair_domain pat.2.2.1 kw).2 pb
    exact ⟨t,k,gt,(yes _).mpr ⟨mk,w,b,kw,pb,(fix.read gen gb (gen.valid _ gb)).mpr m⟩,h⟩
  rintro ⟨t,k,gt,mk,h⟩
  obtain ⟨ml,w,b,kw,pb,pos⟩ := (yes _).mp mk
  have gb := read.follow mi pat gen gu ml gt h kw pb
  exact (bit_true (book.table.code i mi) (gen.valid _ gb)).mp pos G gen gb

end
end IU11121.Spectra.FreshRows
