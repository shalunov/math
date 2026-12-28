import IU11121RowsTapeRoute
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

def Coincidences (V : ZFCModel.{0}) (F h E T H K : V.obj) :=
  ∀ z x, V.mem z H → V.Map x V.omega V.two → ProbeBits V h E z x →
    V.app F x = V.app T z → V.mem x K

def StreamFailure (V : ZFCModel.{0}) (Y b c μ F : V.obj) :=
  V.Map F Y Y ∧ ∀ h E T S, SpareMap V h → Meas V.toSets Y b Y b T →
    IU11121.Positive V.toSets b μ S →
    ∃ H K, CompactTest V Y b c μ S H ∧ V.sub K Y ∧ V.AtMost K V.omegaOne ∧
      Coincidences V F h E T H K

theorem stream_failure {e' d' : V.obj} (std : StandardApp V)
    (sq : ProdSet V.toSets V.two V.omega K)
    (P : Data V K X b c g μ) (Q : Data V V.omega Y e e' d' ν)
    (size : V.AtMost Y V.omegaTwo)
    (left : Axis V K X Y V.empty p)
    (bad : ¬ StreamReading V X b μ Y e p q) :
    ∃ F, StreamFailure V Y e e' ν F := by
  unfold StreamReading at bad
  obtain ⟨F,bad⟩ := not_forall.mp bad
  obtain ⟨mf,no⟩ := not_imp.mp bad
  refine ⟨F,mf,?_⟩
  intro h E T S sp mt pos
  obtain ⟨r,a,d,mr,ev,ch⟩ := tape_route sq P Q left sp E
  obtain ⟨D,rd⟩ := V.cut Y (push F (push r (V.env T)))
    (fun e => V.app (e 1) (V.app (e 2) (e 0)) = V.app (e 3) (e 0)) (by solveTree11121 std)
  have sub : V.sub D Y := fun _ m => ((rd _).mp m).1
  have thin (A) (sa : V.sub A D) (inj : V.InjOn r A) (nh : IU11122.NoNullHull V e ν A) : False :=
    no (ch.transfer (F:=F) mt q (fun _ m => sub _ (sa _ m)) inj nh
      (fun _ m => ((rd _).mp (sa _ m)).2))
  obtain ⟨H,U,cpt,su,sm,w⟩ := thin_exception std Q size mr sub pos thin
  refine ⟨H,U,cpt,su,sm,?_⟩
  intro z x mz mx a eq
  have m := Q.sub cpt.2.2.1 _ mz
  have same := probe_unique sp.1 ((Q.alg.1 _).mp m) mx
    ((Q.alg.1 _).mp (mr.2 _ m).1) a (ev _ m)
  subst x
  exact w _ mz ((rd _).mpr ⟨m,eq⟩)

end
end IU11121.Spectra.FreshRows
