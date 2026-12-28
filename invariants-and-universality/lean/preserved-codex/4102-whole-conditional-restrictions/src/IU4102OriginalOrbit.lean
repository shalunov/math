import IU4102PairedAction

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
variable {s : Setting M} {p : M.obj} (g : Start s)

def Start.Matching (I z o N₀ : M.obj) : Prop :=
  ∀ R T Y₀ Y₁ (w₀ w₁ : N M), Move s R g.D₀ Y₀ → Move s T g.D₁ Y₁ →
    g.Paired R T → Shape s w₀ → Shape s w₁ → Holds s R w₀ → Holds s T w₁ →
    ∃ l : N M, ∀ Y Z, M.mem Y s.P.X → M.mem Z s.P.X → g.layout.Typed Y Z →
      Near M.omega I z o N₀ l.v Y₀ Y → Near M.omega I z o N₀ l.v Y₁ Z →
      Pins s l Y₀ Y → Pins s l Y₁ Z →
      ∀ c₀ c₁ : N M, IU4102.row s.R c₀.v Y → IU4102.row s.R c₁.v Z →
        ∃ v₀ v₁, g.Done v₀ v₁ ∧ Pre w₀ v₀ ∧ Pre w₁ v₁ ∧
          Stage s.P s.L s.W g.D₀ Y (window s.P c₀) v₀ ∧
          Stage s.P s.L s.W g.D₁ Z (window s.P c₁) v₁ ∧
          Seen s Y c₀ v₀ ∧ Seen s Z c₁ v₁

theorem Start.Matching.orbit (b : Batch M) (num : PairNumbering M.omega I z o)
    (bank : ColumnBank M.omega s.P.a I z o e N₀)
    (chart : PhysicalChart M.omega s.P.a I z o N₀ s.P.X p)
    (fit : g.Matching I z o N₀) : g.layout.Orbit I z o N₀ g.Y₀ g.Y₁ := by
  intro U₀ U₁ Y₀ Y₁ d move₀ move₁ acts dw
  obtain ⟨R,r,cr⟩ := g.left.per.thenAction s.P.H acts.left
  obtain ⟨T,t,ct⟩ := g.right.per.thenAction s.P.H acts.right
  have init : g.Paired R T := ⟨r,t,U₀,U₁,acts,cr,ct⟩
  obtain ⟨a₀,ok₀,pin₀,cov₀⟩ := coverDigits s b num bank acts.left ⟨d,dw⟩
  obtain ⟨a₁,ok₁,pin₁,cov₁⟩ := coverDigits s b num bank acts.right ⟨d,dw⟩
  obtain ⟨w₀,sh₀,com₀,all₀⟩ := onTargets s b ok₀ r
  obtain ⟨w₁,sh₁,com₁,all₁⟩ := onTargets s b ok₁ t
  have l := ActionComposite.moves s.P.H s.trees r cr g.left move₀
  have h := ActionComposite.moves s.P.H s.trees t ct g.right move₁
  obtain ⟨j,step⟩ := fit _ _ _ _ w₀ w₁ l h init sh₀ sh₁ com₀ com₁
  refine ⟨_,j.ok,?_⟩
  intro Y Z hY hZ typed' near₀ near₁ base₀ base₁ c cw
  have yx := (s.P.raw _).mpr hY
  have zx := (s.P.raw _).mpr hZ
  obtain ⟨c₀,row₀,close₀⟩ := nearRow s num bank chart cw yx
  obtain ⟨c₁,row₁,close₁⟩ := nearRow s num bank chart cw zx
  obtain ⟨v₀,v₁,⟨R',T',⟨r',t',U₂,U₃,acts',x,y⟩,new₀,new₁⟩,pre₀,pre₁,st₀,st₁,seen₀,seen₁⟩ :=
    step Y Z yx zx typed' near₀ near₁ base₀ base₁ c₀ c₁ row₀ row₁
  obtain ⟨Y₂,mv₂,r₂⟩ := compositeRow s g.left acts'.left r' x new₀ row₀ st₀ seen₀
  obtain ⟨Y₃,mv₃,r₃⟩ := compositeRow s g.right acts'.right t' y new₁ row₁ st₁ seen₁
  have u := shiftHolds s g.left.per r cr ok₀ pin₀ sh₀ com₀ all₀ x (completes_mono pre₀ new₀)
  have v := shiftHolds s g.right.per t ct ok₁ pin₁ sh₁ com₁ all₁ y (completes_mono pre₁ new₁)
  exact ⟨U₂,U₃,Y₂,Y₃,acts',keepDigits s acts.left ok₀ pin₀ cov₀ u,
    keepDigits s acts.right ok₁ pin₁ cov₁ v,mv₂,mv₃,close₀ _ r₂,close₁ _ r₃⟩

#print axioms Start.Matching.orbit
end IU4102Physical
