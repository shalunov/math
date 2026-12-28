import IU11121RowsBitPosts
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

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

variable {test : V.obj → V.obj → Prop}

def SmallTrace (V : ZFCModel.{0}) (I A T : V.obj) :=
  V.AtMost T V.omega ∧ ∀ z, V.mem z T →
    ∃ i l y S, z = V.ordered i (V.ordered l y) ∧ V.mem i I ∧ V.mem l V.omega ∧
      V.sub S I ∧ V.sub S i ∧ FiniteSet V S ∧ V.Map y S A

omit [Countable V.obj] in
theorem trace_support (sc : Schedule D₀ book r X V.omega f)
    (φ : Formula) (R U : V.obj) (alph : V.AtMost A V.omega)
    (sup : ScheduleSupport V f I) (si : V.AtMost I V.omega) :
    ∃ T, SmallTrace V I A T ∧ TraceCode V φ J book.conditions book.edges A R U f I T := by
  obtain ⟨Y,sm,box⟩ := countable_signal_box si alph
  obtain ⟨T,rd⟩ := V.cut Y (push J (push book.conditions (push book.edges
    (push A (push R (push U (push f (V.env I))))))))
    (fun z => ∃ i l y t, z 0 = V.ordered i t ∧ t = V.ordered l y ∧ V.mem i (z 8) ∧
      Signal V φ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) i l y)
    (by repeat' first | apply signalD | apply D.orderedEq | apply D.atom | apply D.some | apply D.both)
  have h : TraceCode V φ J book.conditions book.edges A R U f I T := by
    intro z
    refine ⟨fun m => ((rd _).mp m).2,?_⟩
    rintro ⟨i,l,y,t,rfl,rfl,mi,m⟩
    exact (rd _).mpr ⟨m.contained sc sup box mi (fun _ b _ => b),_,_,_,_,rfl,rfl,mi,m⟩
  have sub : V.sub T Y := fun z m => ((rd z).mp m).1
  refine ⟨T,⟨ZFCModel.trans (sub_bound sub) sm,?_⟩,h⟩
  intro z mz
  obtain ⟨i,l,y,t,rfl,rfl,mi,m⟩ := (h _).mp mz
  obtain ⟨ml,_,S,ss⟩ := m.inside sc sup
  exact ⟨i,l,y,S,rfl,mi,ml,ss⟩

omit [Countable V.obj] in
theorem support_domain (sc : Schedule D₀ book r X V.omega f)
    (sup : ScheduleSupport V f I) (re : Records D₀ book r X f g)
    (fus : ExactFusion D₀ g s) (i : V.obj) : Dom V.toSets s i ↔ V.mem i I := by
  rw [fus.domain,sup]
  constructor
  · rintro ⟨n,m⟩
    obtain ⟨_,_,_,_,_,e⟩ := re _ n.num
    exact ⟨_,_,_,_,_,_,_,e.entry,(e.listed.1 _).mpr m⟩
  rintro ⟨n,_,_,_,_,_,_,h,m⟩
  have mn := (pair_domain sc.1.choose_spec h).1
  obtain ⟨_,_,_,_,_,e⟩ := re _ mn
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := sc.unique e.entry h
  exact ⟨⟨_,mn⟩,(e.listed.1 _).mp m⟩

omit [Countable V.obj] in
theorem BaseChange.posted (bc : BaseChange V W ι) (test : W.obj → W.obj → Prop)
    (mq : V.Map Q V.omega B) (mn : V.mem n V.omega) :
    Posted W test (ι Q) (ι n) ↔ Posted V (fun j x => test (ι j) (ι x)) Q n := by
  unfold Posted
  rw [bc.app mq mn]
  constructor
  · rintro ⟨y,my,h⟩
    obtain ⟨u,mu,rfl⟩ := (bc.members _ _).mp my
    exact ⟨u,mu,(bc.matches_stems test).mp h⟩
  rintro ⟨u,m,h⟩
  exact ⟨_,(bc.mem _ _).mpr m,(bc.matches_stems test).mpr h⟩

end
end IU11121.Spectra.FreshRows
