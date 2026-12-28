import IU11121RowsStageDigit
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

theorem BaseChange.matches_stems (bc : BaseChange V W ι) (test : W.obj → W.obj → Prop) :
    MatchesStems W test (ι y) ↔ MatchesStems V (fun i x => test (ι i) (ι x)) y := by
  constructor
  · exact fun m _ _ k => m _ _ ((bc.edge _ _ _).mpr k)
  intro h i x k
  obtain ⟨j,u,m,rfl,rfl⟩ := bc.entry k
  exact h _ _ m

theorem BaseChange.query (bc : BaseChange V W ι) :
    QueryAt W (ι R) (W.succ (ι n)) (ι x) ↔ QueryAt V R (V.succ n) x := by
  rw [← bc.succ]
  constructor
  · rintro ⟨k,t,rfl,m⟩
    obtain ⟨a,b,e,c,d⟩ := bc.entry m
    obtain ⟨u,v,rfl,h,rfl⟩ := bc.unpair c
    have g := bc.inject d
    have l := bc.inject h
    subst u b
    exact ⟨v,_,rfl,e⟩
  rintro ⟨k,t,rfl,m⟩
  exact ⟨_,_,bc.ordered x k,(bc.edge _ _ _).mpr m⟩

theorem BaseChange.pattern_hit (bc : BaseChange V W ι) (test : W.obj → W.obj → Prop) :
    (∃ y, W.atPair (ι T) (ι i) (W.ordered (ι l) y) ∧ MatchesStems W test y) ↔
      ∃ y, V.atPair T i (V.ordered l y) ∧ MatchesStems V (fun j u => test (ι j) (ι u)) y := by
  constructor
  · rintro ⟨y,k,m⟩
    obtain ⟨a,b,e,c,d⟩ := bc.entry k
    obtain ⟨u,v,rfl,h,rfl⟩ := bc.unpair d
    have g := bc.inject c
    have eq := bc.inject h
    subst u a
    exact ⟨v,e,(bc.matches_stems test).mp m⟩
  rintro ⟨y,k,m⟩
  exact ⟨ι y,by rw [← bc.ordered];exact (bc.edge _ _ _).mpr k,(bc.matches_stems test).mpr m⟩

theorem BaseChange.sampled (bc : BaseChange V W ι) (test : W.obj → W.obj → Prop) :
    SampledCell W test (ι R) (ι T) (ι i) (ι x) ↔
      SampledCell V (fun j u => test (ι j) (ι u)) R T i x := by
  constructor
  · intro m n
    obtain ⟨l,nl,q,h⟩ := m ⟨_,(bc.nat _).mpr n.num⟩
    obtain ⟨a,ma,e⟩ := bc.naturals l.num
    have s := ProductSpace.N.sub.mp nl
    rw [← e] at s q h
    exact ⟨⟨_,ma⟩,ProductSpace.N.sub.mpr ((bc.sub _ _).mp s),
      bc.query.mp q,(bc.pattern_hit test).mp h⟩
  intro m n
  obtain ⟨a,ma,e⟩ := bc.naturals n.num
  obtain ⟨l,nl,q,h⟩ := m ⟨_,ma⟩
  refine ⟨⟨_,(bc.nat _).mpr l.num⟩,?_,bc.query.mpr q,(bc.pattern_hit test).mpr h⟩
  apply ProductSpace.N.sub.mpr
  rw [← e]
  exact (bc.sub _ _).mpr (ProductSpace.N.sub.mp nl)

end
end IU11121.Spectra.FreshRows
