import IU11121RowsDecodeName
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

def TagLabels (V : ZFCModel.{0}) (c B : V.obj) :=
  Labels V c B ∧ ∀ n x, V.mem n V.omega → V.mem x V.two → ∃ u, V.atPair B (V.ordered n x) u

theorem tag_labels (V : ZFCModel.{0}) (c : V.obj) : ∃ B, TagLabels V c B := by
  obtain ⟨X,hX⟩ := V.cartesian V.omega V.two
  obtain ⟨B,h,r⟩ := IU11121.Extension.family (x:=X) (fun y _ => labels_total V c y)
  exact ⟨B,h,fun _ _ m t => r _ ((product_entry hX _ _).mpr ⟨m,t⟩)⟩

theorem tag_members [Countable V.obj] (book : ScaleBook D₀) (code : AboveFormula φ)
    (lab : TagLabels V D₀.presentation.carrier B)
    (tag : ValidTagName V φ J book.conditions book.edges D₀.presentation.carrier B T z)
    (gen : Generic D₀.order G₀) (v : gen.Domain) :
    gen.mem v (gen.name z) ↔ ∃ n x, V.mem n V.omega ∧ V.mem x V.two ∧
      DecodeBit D₀ book G₀ T n x ∧ check D₀.presentation gen (V.ordered n x) = v := by
  rw [gen.members]
  constructor
  · rintro ⟨u,p,gp,m,rfl⟩
    obtain ⟨_,n,x,y,a,t,mn,mx,rfl,au,rfl,xy,h⟩ := (tag _ _).mp m
    exact ⟨n,x,mn,mx,⟨y,xy,p,gp,(shows_iff book code (gen.valid _ gp)).mp h⟩,
      check_eq D₀.presentation gen ⟨B,lab.1,au⟩⟩
  rintro ⟨n,x,mn,mx,⟨y,xy,p,gp,h⟩,rfl⟩
  obtain ⟨u,au⟩ := lab.2 _ _ mn mx
  exact ⟨u,p,gp,(tag _ _).mpr ⟨(D₀.presentation.valid _).mpr (gen.valid _ gp),n,x,y,_,_,
    mn,mx,rfl,au,rfl,xy,(shows_iff book code (gen.valid _ gp)).mpr h⟩,
    (check_eq D₀.presentation gen ⟨B,lab.1,au⟩).symm⟩

theorem tag_eval [Countable V.obj] (book : ScaleBook D₀) (code : AboveFormula φ)
    (lab : TagLabels V D₀.presentation.carrier B)
    (tag : ValidTagName V φ J book.conditions book.edges D₀.presentation.carrier B T z)
    (gen : Generic D₀.order G₀)
    {a : (extension D₀.presentation gen).obj}
    (ma : (extension D₀.presentation gen).Map a (check D₀.presentation gen V.omega)
      (check D₀.presentation gen V.two))
    (ev : ∀ n x, V.mem n V.omega → (DecodeBit D₀ book G₀ T n x ↔
      (extension D₀.presentation gen).app a (check D₀.presentation gen n) =
        check D₀.presentation gen x)) :
    gen.name z = a := by
  let W := extension D₀.presentation gen
  let j := check D₀.presentation gen
  have bc := ground_change D₀.presentation gen
  apply W.laws.ext
  intro v
  refine (tag_members book code lab tag gen v).trans ?_
  constructor
  · rintro ⟨n,x,mn,_,d,rfl⟩
    rw [bc.ordered,← (ev _ _ mn).mp d]
    exact (ma.2 _ ((bc.mem _ _).mpr mn)).2
  intro m
  obtain ⟨u,mu,rfl⟩ := ma.1 _ m
  obtain ⟨n,mn,rfl⟩ := (bc.members _ _).mp mu
  obtain ⟨x,mx,e⟩ := (bc.members _ _).mp (ma.2 _ mu).1
  exact ⟨n,x,mn,mx,(ev _ _ mn).mpr e.symm,by rw [bc.ordered,e]⟩

end
end IU11121.Spectra.FreshRows
