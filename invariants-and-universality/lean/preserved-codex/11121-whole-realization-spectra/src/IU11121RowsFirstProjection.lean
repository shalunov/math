import IU11121RowsRunForward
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

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

variable {D' Y' F' y' r' S' : W.obj}

def AlwaysLive (V : ZFCModel.{0}) (L h p S : V.obj) :=
  ∀ {W : ZFCModel.{0}} {ι : V.obj → W.obj}, BaseChange V W ι →
    ∀ z, Adherent W (ι L) (ι S) z → W.Map z (ι L) W.two →
      Reaches W (ι p) (ι h) z

theorem live_projection (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (mass : InternalTree.Positive V.toSets κ N p T r)
    (sq : V.Product V.omega V.omega J) (law : Data V L Z b c g μ)
    (mh : V.Map h J L) (inj : V.InjOn h J) :
    ∃ S, IU11121.Positive V.toSets b μ S ∧ AlwaysLive V L h p S := by
  obtain ⟨X,d,e,f,ν,Q⟩ := Data.for_bits V J
  obtain ⟨m,pm,sus⟩ := positive_mass tr.2.1 mass 1
  rw [one_mul] at sus
  obtain ⟨v,wv⟩ := low_set 1 m
  obtain ⟨A,ma,le,_,read⟩ := tape_law std sc tr sq Q pm wv sus
  have pa : IU11121.Positive V.toSets d ν A :=
    ⟨ma,fun eq => weight_pos ProductSpace.N.one_pos pm wv (empty_bound (by rwa [eq] at le))⟩
  obtain ⟨u,ln⟩ := lens_of Q.alg.1 law.alg.1 mh inj
  obtain ⟨S,pos,pre⟩ := lens_pos law Q ln pa
  obtain ⟨B,im⟩ := lens_image std X u S
  have live (x) (mx : V.mem x B) : V.Map x J V.two ∧ LiveTape V κ N p T x := by
    obtain ⟨l,w,mw,rfl⟩ := (im _).mp mx
    exact ⟨(Q.alg.1 _).mp l,((read _).mp ((pre _).mp mw).2).2⟩
  refine ⟨S,pos,?_⟩
  intro W ι bc z near mz
  obtain ⟨x,mx,ev⟩ := IU11122.compose_internal (bc.map mh) mz
  have row : RowView W (ι J) (ι h) z x := fun _ m => (ev _ m).symm
  have adh := im.project_new bc (law.sub pos.1) law.alg.1 Q.alg.1 ln near row
  obtain ⟨_,mp⟩ := tr.1
  exact (reaches_iff (bc.map mp) (bc.map mh) mz mx row).mpr
    (adh.runs_forward std bc sc tr sq live mx)

theorem AlwaysLive.first (al : AlwaysLive V L (V.app f V.empty) p S)
    (mf : V.Map f V.omega B) (rows : WalkingRows V J L f)
    (mp : V.Map p T A) (bc : BaseChange V W ι)
    (near : Adherent W (ι L) (ι S) H₁) (mz : W.Map H₁ (ι L) W.two)
    (rec' : Recorded W (ι J) (ι f) (ι p) H₁ F') :
    ∃ x, W.Map x (ι J) W.two ∧ RowView W (ι J) (ι (V.app f V.empty)) H₁ x ∧
      MatchesTape W (ι p) (ι T) F' x := by
  have rf (n) (mn : W.mem n W.omega) : W.Map (W.app (ι f) n) (ι J) (ι L) := by
    obtain ⟨i,mi,rfl⟩ := bc.naturals mn
    rw [bc.app mf mi]
    exact bc.map (rows _ mi)
  obtain ⟨n,x,pick,mx,row,hit⟩ := rec'.trial (bc.map mp) mz rf
  have e : W.app (ι f) W.empty = ι (V.app f V.empty) := by
    rw [← bc.empty,bc.app mf V.laws.infinity.1.1]
  have first : PickTrial W (ι p) (ι f) H₁ W.empty := by
    refine ⟨W.laws.infinity.1.1,?_,fun _ k => (W.laws.empty_spec _ k).elim⟩
    rw [e]
    exact al bc _ near mz
  obtain rfl := first.det pick
  rw [e] at row
  exact ⟨x,mx,row,hit⟩

end
end IU11121.Spectra.FreshRows
