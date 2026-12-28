import IU11121RowsLockOutput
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

def FibreSet (V : ZFCModel.{0}) (p i a : V.obj) := ∀ x, V.atPair p i x ↔ V.mem x a

def Twin (V : ZFCModel.{0}) (p a b : V.obj) :=
  FibreSet V p V.empty a ∧ FibreSet V p V.one b

theorem twin_pack (pr : V.Product V.two U X) (sa : V.sub a U) (sb : V.sub b U) :
    ∃ p, V.sub p X ∧ Twin V p a b := by
  obtain ⟨p,cut⟩ := V.cut X (push a (push b (push V.empty (V.env V.one))))
    (fun s => (∃ x, V.mem x (s 1) ∧ s 0 = V.ordered (s 3) x) ∨
      (∃ y, V.mem y (s 2) ∧ s 0 = V.ordered (s 4) y)) (by sets16410)
  refine ⟨p,fun _ m => ((cut _).mp m).1,?_,?_⟩
  · intro x
    unfold IU16410.Sets.atPair
    rw [cut]
    refine ⟨?_,fun m => ⟨(pr _).mpr ⟨_,_,(two_iff V.laws _).mpr (.inl rfl),sa _ m,rfl⟩,
      .inl ⟨x,m,rfl⟩⟩⟩
    rintro ⟨_,⟨y,my,e⟩|⟨y,_,e⟩⟩
    · exact (ordered_inj (M:=V) e).2.symm ▸ my
    exact False.elim ((one_ne V.laws) (ordered_inj (M:=V) e).1.symm)
  intro x
  unfold IU16410.Sets.atPair
  rw [cut]
  refine ⟨?_,fun m => ⟨(pr _).mpr ⟨_,_,(two_iff V.laws _).mpr (.inr rfl),sb _ m,rfl⟩,
    .inr ⟨x,m,rfl⟩⟩⟩
  rintro ⟨_,⟨y,_,e⟩|⟨y,my,e⟩⟩
  · exact False.elim ((one_ne V.laws) (ordered_inj (M:=V) e).1)
  exact (ordered_inj (M:=V) e).2.symm ▸ my

theorem FibreSet.unique (h : FibreSet V p i a) (k : FibreSet V p i b) : a = b :=
  V.laws.ext _ _ fun x => (h x).symm.trans (k x)

theorem FibreSet.lift (f : FibreSet V p i a) (bc : BaseChange V W ι) :
    FibreSet W (ι p) (ι i) (ι a) := by
  intro x
  constructor
  · intro e
    obtain ⟨u,mu,eq⟩ := (bc.members _ _).mp e
    obtain ⟨j,v,rfl,h,rfl⟩ := bc.unpair eq
    obtain rfl := bc.inject h
    exact (bc.mem _ _).mpr ((f _).mp mu)
  intro mx
  obtain ⟨u,mu,rfl⟩ := (bc.members _ _).mp mx
  exact (bc.edge _ _ _).mpr ((f _).mpr mu)

theorem BaseChange.one_eq (h : BaseChange V W ι) : ι V.one = W.one := by
  change ι (V.succ V.empty) = W.succ W.empty
  rw [h.succ,h.empty]

theorem Twin.lift (f : Twin V p a b) (bc : BaseChange V W ι) :
    Twin W (ι p) (ι a) (ι b) := by
  exact ⟨bc.empty ▸ f.1.lift bc,bc.one_eq ▸ f.2.lift bc⟩

end
end IU11121.Spectra.FreshRows
