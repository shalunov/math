import IU11121RowsPackingKey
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

theorem AnswerSpace.lift (p : AnswerSpace V X) (bc : BaseChange V W ι)
    (o : ι V.omegaOne = W.omegaOne) : AnswerSpace W (ι X) := by
  obtain ⟨K,L,r,s,t⟩ := p
  refine ⟨_,_,?_,?_,bc.prod t⟩
  · rw [← bc.omega];exact bc.prod r
  rw [← bc.two,← o];exact bc.prod s

def FirstCode (V : ZFCModel.{0}) (D w : V.obj) :=
  FibreSet V D (V.ordered V.empty V.empty) w

def InAnswer (V : ZFCModel.{0}) (D x : V.obj) :=
  ∃ j, V.mem j V.omegaOne ∧ FibreSet V D (V.ordered V.one j) x

theorem AnswerSpace.pack (sp : AnswerSpace V X) (std : StandardApp V)
    (sy : Space V V.omega Y) (mw : V.Map w V.omega V.omega)
    (sub : V.sub H Y) (sm : V.AtMost H V.omegaOne) :
    ∃ D, V.sub D X ∧ FirstCode V D w ∧ ∀ x, V.mem x H → InAnswer V D x := by
  obtain ⟨K,L,r,s,t⟩ := sp
  obtain ⟨f,mf,inj⟩ := sm
  obtain ⟨D,rd⟩ := V.cut X (push w (push H (V.env f)))
    (fun a => (∃ z, V.mem z (a 1) ∧ a 0 = V.ordered (V.ordered V.empty V.empty) z) ∨
      (∃ x z, V.mem x (a 2) ∧ V.mem z x ∧
        a 0 = V.ordered (V.ordered V.one (V.app (a 3) x)) z)) (by solveTree11121 std)
  have z : V.mem V.empty V.omegaOne :=
    V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1
  have two : V.sub V.two V.omega := V.omega_ord.1 _
    (V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1))
  refine ⟨D,fun _ m => ((rd _).mp m).1,?_,?_⟩
  · intro u
    unfold IU16410.Sets.atPair
    rw [rd]
    constructor
    · rintro ⟨_,⟨v,m,e⟩|⟨x,v,_,_,e⟩⟩
      · exact (ordered_inj (M:=V) e).2.symm ▸ m
      exact False.elim ((one_ne V.laws)
        (ordered_inj (M:=V) (ordered_inj (M:=V) e).1).1.symm)
    intro m
    have l := (s _).mpr ⟨_,_,(two_iff V.laws _).mpr (.inl rfl),z,rfl⟩
    exact ⟨(t _).mpr ⟨_,_,l,omega_graph r mw _ m,rfl⟩,.inl ⟨_,m,rfl⟩⟩
  intro x mx
  refine ⟨_,(mf.2 _ mx).1,?_⟩
  intro u
  unfold IU16410.Sets.atPair
  rw [rd]
  constructor
  · rintro ⟨_,⟨v,_,e⟩|⟨y,v,my,mv,e⟩⟩
    · exact False.elim ((one_ne V.laws)
        (ordered_inj (M:=V) (ordered_inj (M:=V) e).1).1)
    obtain ⟨e₁,rfl⟩ := ordered_inj (M:=V) e
    obtain rfl := inj _ _ mx my (ordered_inj (M:=V) e₁).2
    exact mv
  intro mu
  have l := (s _).mpr ⟨_,_,(two_iff V.laws _).mpr (.inr rfl),(mf.2 _ mx).1,rfl⟩
  have mx' := (sy _).mp (sub _ mx)
  have m : V.Map x V.omega V.omega :=
    ⟨mx'.1,fun _ k => ⟨two _ (mx'.2 _ k).1,(mx'.2 _ k).2⟩⟩
  exact ⟨(t _).mpr ⟨_,_,l,omega_graph r m _ mu,rfl⟩,.inr ⟨x,u,mx,mu,rfl⟩⟩

theorem FirstCode.down (bc : BaseChange V W ι) (fc : FirstCode W (ι D) A₁) :
    ∃ w, ι w = A₁ := by
  unfold FirstCode at fc
  rw [← bc.empty,← bc.ordered] at fc
  exact FibreSet.down bc fc

theorem InAnswer.down (bc : BaseChange V W ι) (eq : ι A = W.omegaOne)
    (t : InAnswer W (ι D) x₁) : ∃ x, ι x = x₁ := by
  obtain ⟨j,m,k⟩ := t
  rw [← eq] at m
  obtain ⟨i,_,rfl⟩ := (bc.members _ _).mp m
  rw [← bc.one_eq,← bc.ordered] at k
  exact FibreSet.down bc k

end
end IU11121.Spectra.FreshRows
