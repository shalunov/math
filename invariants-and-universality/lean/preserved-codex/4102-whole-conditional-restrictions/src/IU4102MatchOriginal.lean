import IU4102GuardedOriginal
import IU4102CleanTransport
import IU4102PreparedSplitAligned
import IU4102PublishedBounds

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}

open IU4101Fusion IU4101Chart IU4101CanonicalRawPoint IU4102PreparedSplit
open IU4101LookupPoolAlignment IU4101Lock

/-- The local extension problem for the actual prepared pair. The chart is
arbitrary with the given flags. In particular no observer appears here. -/
def PreparedFit (s : Setting M) (b : Batch M) (I z o N₀ : M.obj) : Prop :=
  ∀ x y k, Earlier s b x y k → Private (bookOf s b) y x k →
    ∃ local₀ local₁ : Prop, ∀ i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁,
      IU4102.succ k i → IU4102.succ i j →
      PairSide M.omega s.P.a s.L s.W k i j c₀ p₀ q₀ e₀ (Private (bookOf s b) x y k) local₀ →
      PairSide M.omega s.P.a s.L s.W k i j c₁ p₁ q₁ e₁ True local₁ →
      OpenTypedChart M.omega s.P.a I z o N₀ s.P.X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ →
      ∃ Y Z, Reindexed M.omega s.P.a s.L s.W (prepared (bookOf s b) x) Y ∧
        Reindexed M.omega s.P.a s.L s.W (prepared (bookOf s b) y) Z ∧
        TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ Y Z ∧
        CleanPair s.z k c₀ c₁ (IU4101LookupPoolAlignment.Aligned b.p) Y Z ∧
        FiniteFit M.omega s.P.a s.L s.W I z o N₀ s.z k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁ Y Z

def OriginalFit (s : Setting M) : Prop :=
  ∀ (b : Batch M) (D₀ I z o e N₀ : M.obj), Actual s b D₀ → PairNumbering M.omega I z o →
    ColumnBank M.omega s.P.a I z o e N₀ → PreparedFit s b I z o N₀

variable {θ F₀ t u S J U D D₀ m : M.obj}

theorem PreparedFit.separate (s : Setting M) (b : Batch M) (ad : IU4102.AD M.omega)
    (phy : PhysicalFamily M.omega s.P.a s.L s.W s.P.X s.P.O s.J s.B s.E θ F₀
      t I z o e N₀ h u v T S J U D)
    (guards : GuardedTypes s I z o N₀ F₀ t J (IU4101LookupPoolAlignment.Aligned b.p))
    (fit : PreparedFit s b I z o N₀)
    (prior : Earlier s b x y k) (priv : Private (bookOf s b) y x k)
    (fi : IU4102.val F₀ i f) (ib : IU4102.val J i B) (kb : M.mem k B) :
    ¬ Observed t f (prepared (bookOf s b) x) (prepared (bookOf s b) y) := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  obtain ⟨l,r,match'⟩ := fit x y k prior priv
  obtain ⟨i',j',c₀,c₁,p₀,p₁,q₀,q₁,e₀,e₁,V₀,V₁,D',ki,ij,left,right,full,neg,pins⟩ :=
    guards (Private (bookOf s b) x y k) l r k prior.here
  obtain ⟨Y,Z,mv₀,mv₁,seed,cl,ff⟩ := match' _ _ _ _ _ _ _ _ _ _ _ _ ki ij left right full
  have eq := diag.observedReindexed (f := f) s.P.H s.P.hw s.trees.height s.trees.ladders
    s.tower phy.classes phy.read mv₀ mv₁
  have yx := (diag.reindexedClass s.P.H s.P.hw s.trees.height s.trees.ladders s.tower mv₀).2.1
  have zx := (diag.reindexedClass s.P.H s.P.hw s.trees.height s.trees.ladders s.tower mv₁).2.1
  exact fun obs => ff.notObserved s.P.H s.trees diag s.tower phy.classes phy.read phy.numbering
    phy.bank phy.chart phy.product ad prior.here ki ij s.zero s.za left right yx zx seed full cl
    pins neg _ _ _ fi ib kb (eq.mp obs)

#print axioms PreparedFit.separate
end IU4102.Native
