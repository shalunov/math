import IU11121RowsCofinalRead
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

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

def ValidTagName (V : ZFCModel.{0}) (φ : Formula) (J C E c B T z : V.obj) :=
  ∀ u p, V.atPair z u p ↔ V.mem p c ∧ ∃ n x y a t, V.mem n V.omega ∧ V.mem x V.two ∧
    a = V.ordered n x ∧ V.atPair B a u ∧ t = V.ordered n y ∧ V.atPair T x t ∧ ShowCode V φ J C E p y

theorem tagNameD (V : ZFCModel.{0}) (φ : Formula) (J C E c B T z : Nat) :
    V.D (fun s => ValidTagName V φ (s J) (s C) (s E) (s c) (s B) (s T) (s z)) := by
  unfold ValidTagName
  repeat' first | apply showD | apply D.atPair | apply D.atom | apply D.orderedEq |
    apply D.iff | apply D.both | apply D.every | apply D.some | apply liftatom |
    apply tIndex | apply tOmega | apply tSucc | apply tEmpty

theorem tag_name (V : ZFCModel.{0}) (φ : Formula) (J C E c B T : V.obj) :
    ∃ z, ValidTagName V φ J C E c B T z := by
  let X := V.sUnion (V.sUnion B)
  obtain ⟨Z,pr⟩ := V.cartesian X c
  obtain ⟨z,h⟩ := V.cut Z (push J (push C (push E (push B (V.env T)))))
    (fun s => ∃ u p n x y a t, s 0 = V.ordered u p ∧ V.mem n V.omega ∧ V.mem x V.two ∧
      a = V.ordered n x ∧ V.atPair (s 4) a u ∧ t = V.ordered n y ∧ V.atPair (s 5) x t ∧
      ShowCode V φ (s 1) (s 2) (s 3) p y)
    (by repeat' first | apply showD | apply D.atPair | apply D.orderedEq | apply D.both |
          apply D.some | apply liftatom | apply tIndex | apply tOmega | apply tSucc | apply tEmpty)
  refine ⟨z,?_⟩
  intro u p
  constructor
  · intro m
    obtain ⟨mz,b,d,n,x,y,a,t,eq,h⟩ := (h _).mp m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    exact ⟨((product_entry pr _ _).mp mz).2,n,x,y,a,t,h⟩
  rintro ⟨m,n,x,y,a,t,mn,mx,rfl,au,rfl,xy,s⟩
  exact (h _).mpr ⟨(product_entry pr _ _).mpr ⟨second_bound au,m⟩,u,p,n,x,y,_,_,
    rfl,mn,mx,rfl,au,rfl,xy,s⟩

end
end IU11121.Spectra.FreshRows
