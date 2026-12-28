import IU11121RowsCellDemand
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

def CellRequirements (d : MeasuredIteration V Z J) (book : ScaleBook d) (f R : V.obj) :=
  Requirements d R ∧ ∀ p n i H, AsksFor V R p n i H →
    CellDemand V book.conditions book.edges d.presentation.edges f p n i H

theorem cell_requirements [Countable V.obj] (book : ScaleBook D₀) (clock : CellClock V A f) :
    ∃ R, CellRequirements D₀ book f R := by
  let T := D₀.presentation.carrier
  obtain ⟨U,h⟩ := V.cartesian T V.omega
  obtain ⟨S,s⟩ := V.cartesian U J
  obtain ⟨Y,y⟩ := V.cartesian S (V.power T)
  obtain ⟨R,rd⟩ := V.cut Y (push book.conditions (push book.edges
    (push D₀.presentation.edges (V.env f))))
    (fun z => ∃ p n i H a b, a = V.ordered p n ∧ b = V.ordered a i ∧
      z 0 = V.ordered b H ∧ CellDemand V (z 1) (z 2) (z 3) (z 4) p n i H)
    (by repeat' first | apply cellDemandD | apply D.orderedEq | apply D.both | apply D.some)
  refine ⟨R,?_,?_⟩
  · intro p n i hp mn mi dp
    obtain ⟨H,sub,hd⟩ := cell_demand book f p n i
    have a := (h (V.ordered p n)).mpr ⟨_,_,(D₀.presentation.valid _).mpr hp,mn,rfl⟩
    have b := (s (V.ordered (V.ordered p n) i)).mpr ⟨_,_,a,mi,rfl⟩
    refine ⟨H,⟨_,_,rfl,rfl,?_⟩,cell_dense clock book hp mi dp hd⟩
    exact (rd _).mpr ⟨(y _).mpr ⟨_,_,b,(V.laws.power_spec _ _).mpr sub,rfl⟩,
      p,n,i,H,_,_,rfl,rfl,rfl,hd⟩
  rintro p n i H ⟨a,b,rfl,rfl,key⟩
  obtain ⟨p',n',i',H',a,b,rfl,rfl,eq,m⟩ := ((rd _).mp key).2
  obtain ⟨j,rfl⟩ := ordered_inj (M:=V) eq
  obtain ⟨k,rfl⟩ := ordered_inj (M:=V) j
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) k
  exact m

theorem CellDemand.read (hd : CellDemand V book.conditions book.edges D₀.presentation.edges f p n i H)
    (key : QueryAt V f n x) (mi : V.mem i J) (hp : D₀.order.valid p)
    (mw : V.mem w H) (pu : Forcing.Prefix V.toSets w i u) :
    Forcing.Refines D₀.order w p ∧ BitFixed V (book.table.code i mi).carrier
      (book.table.code i mi).edges x (V.app p i) u := by
  obtain ⟨h,tests⟩ := (hd _).mp mw
  obtain ⟨t,v,c,e,pt,pv,hc,he,fix⟩ := tests _ key
  obtain rfl := (book.table.conditions _ mi _).mp hc
  obtain rfl := (book.table.edges _ mi _).mp he
  obtain rfl := unique_prefix V.laws pu pv
  have sp : Supported V J p := hp.1.1
  rw [sp.eval pt]
  exact ⟨(D₀.presentation.edge _ _).mp h,fix⟩

end
end IU11121.Spectra.FreshRows
