import IU11121RowsCoverMass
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

open IU11121 (Probability UnionOf AE)
open IU11122 (Observed obs_congr obs_not obs_and obs_const obs_imp)
variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}

open IU11121 (Meas Pre ProdSet FirstMarginal)

def Transposes (V : ZFCModel.{0}) (i f : V.obj) :=
  ∀ x y, V.mem x i → V.mem y i → V.app f (V.ordered x y) = V.ordered y x

theorem transpose_pre (law : Law V i b μ p d ρ) (fl : Transposes V i f)
    (ma : V.mem a b) (mc : V.mem c b) (ab : ProdSet V.toSets a c u)
    (ba : ProdSet V.toSets c a v) : Pre V.toSets p f u v := by
  intro z
  constructor
  · intro m
    obtain ⟨x,y,mx,my,rfl⟩ := (ba _).mp m
    have xi := event_subset law.1.2.1.1 mc _ mx
    have yi := event_subset law.1.2.1.1 ma _ my
    exact ⟨(prod_mem law.2.1.1).mpr ⟨xi,yi⟩,by rw [fl _ _ xi yi];exact (prod_mem ab).mpr ⟨my,mx⟩⟩
  rintro ⟨mz,t⟩
  obtain ⟨x,y,mx,my,rfl⟩ := (law.2.1.1 _).mp mz
  rw [fl _ _ mx my] at t
  exact (prod_mem ba).mpr ((prod_mem ab).mp t).symm

theorem transpose_meas (law : Law V i b μ p d ρ) :
    ∃ f, Meas V.toSets p d p d f ∧ Transposes V i f := by
  have prod := law.2.1
  obtain ⟨r,hr⟩ := V.relate p p (V.env i)
    (fun e => ∃ x y, e 0 = V.ordered x y ∧ e 1 = V.ordered y x) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select hr (by
    intro z mz
    obtain ⟨x,y,mx,my,rfl⟩ := (prod.1 _).mp mz
    exact ⟨_,(prod_mem prod.1).mpr ⟨my,mx⟩,x,y,rfl,rfl⟩)
  have fl : Transposes V i f := by
    intro x y mx my
    obtain ⟨a,c,e,h⟩ := ev _ ((prod_mem prod.1).mpr ⟨mx,my⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact h
  obtain ⟨v,hv⟩ := V.cut d (push d (push p (V.env f)))
    (fun z => ∃ t, V.mem t (z 1) ∧ Pull V (z 2) (z 3) (z 0) t) (by unfold Pull; sets16410)
  have code (a) : V.mem a v ↔ V.mem a d ∧ Readable V p d f a :=
    (hv _).trans (and_congr_right fun _ => exists_congr fun _ =>
      and_congr_right fun _ => pull_iff (V := V) mf)
  have sub : V.sub d v := by
    apply prod.2.2.2 v
    · exact read_sigma prod.2.1 prod.2.1 mf ⟨p,prod.2.1.2.1,
        fun _ => ⟨fun m => ⟨m,(mf.2 _ m).1⟩,And.left⟩⟩ code
    rintro a ⟨s,t,ms,mt,pa⟩
    obtain ⟨w,pw⟩ := V.cartesian t s
    exact (code _).mpr ⟨prod.2.2.1 _ ⟨_,_,ms,mt,pa⟩,
      w,prod.2.2.1 _ ⟨_,_,mt,ms,pw⟩,transpose_pre law fl ms mt pa pw⟩
  exact ⟨f,⟨mf,fun _ m => ((code _).mp (sub _ m)).2⟩,fl⟩

end
end IU11121.Spectra.FreshRows
