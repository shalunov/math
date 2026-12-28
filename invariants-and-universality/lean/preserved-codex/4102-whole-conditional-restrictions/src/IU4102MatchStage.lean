import IU4102CoverDigits
import IU4102OrbitBranch

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
variable {s : Setting M}

structure Layout (s : Setting M) where
  k : M.obj
  i : M.obj
  j : M.obj
  c₀ : M.obj
  c₁ : M.obj
  p₀ : M.obj
  p₁ : M.obj
  q₀ : M.obj
  q₁ : M.obj
  e₀ : M.obj
  e₁ : M.obj
  priv₀ : Prop
  priv₁ : Prop
  local₀ : Prop
  local₁ : Prop
  ka : M.mem k s.P.a
  ki : IU4102.succ k i
  ij : IU4102.succ i j
  left : PairSide M.omega s.P.a s.L s.W k i j c₀ p₀ q₀ e₀ priv₀ local₀
  right : PairSide M.omega s.P.a s.L s.W k i j c₁ p₁ q₁ e₁ priv₁ local₁

variable (F : Layout s)

abbrev Layout.Actions (U T : M.obj) :=
  JointBanks M.omega s.P.a s.L s.W F.k F.i F.j F.c₀ F.c₁ F.p₀ F.p₁ F.q₀ F.q₁ F.e₀ F.e₁ U T

abbrev Layout.Typed (Y Z : M.obj) :=
  TypedPair F.k F.i F.j F.c₀ F.c₁ F.p₀ F.p₁ F.q₀ F.q₁ F.e₀ F.e₁ Y Z

abbrev Layout.Orbit (I z o N₀ D₀ D₁ : M.obj) :=
  FiniteOrbit M.omega s.P.a s.L s.W I z o N₀ s.z F.k F.i F.j F.c₀ F.c₁ F.p₀ F.p₁
    F.q₀ F.q₁ F.e₀ F.e₁ D₀ D₁

abbrev Move (s : Setting M) (U D Y : M.obj) := DiagramMove M.omega s.P.a s.L s.W U D Y
abbrev Holds (s : Setting M) (U : M.obj) (w : N M) := Completes s.P.a s.P.I U w
abbrev Shape (s : Setting M) (w : N M) := ClosedShape s.P s.L s.W w
abbrev Seen (s : Setting M) (Y : M.obj) (c v : N M) :=
  Visited (look (scheduled s.P s.L s.W Y c)) v (lo (scheduled s.P s.L s.W Y c))
abbrev Pins (s : Setting M) (l : N M) (Y₀ Y : M.obj) :=
  ∀ m x, M.mem m l.v → (IU4102.rel Y s.z m x ↔ IU4102.rel Y₀ s.z m x)

def Layout.Matching (I z o N₀ D₀ D₁ : M.obj) : Prop :=
  ∀ U₀ U₁ Y₀ Y₁ (w₀ w₁ : N M), Move s U₀ D₀ Y₀ → Move s U₁ D₁ Y₁ →
    F.Actions U₀ U₁ → Shape s w₀ → Shape s w₁ → Holds s U₀ w₀ → Holds s U₁ w₁ →
    ∃ l : N M, ∀ Y Z, M.mem Y s.P.X → M.mem Z s.P.X → F.Typed Y Z →
      Near M.omega I z o N₀ l.v Y₀ Y → Near M.omega I z o N₀ l.v Y₁ Z →
      Pins s l Y₀ Y → Pins s l Y₁ Z →
      ∀ c₀ c₁ : N M, IU4102.row s.R c₀.v Y → IU4102.row s.R c₁.v Z →
        ∃ v₀ v₁ U₂ U₃, F.Actions U₂ U₃ ∧ Pre w₀ v₀ ∧ Pre w₁ v₁ ∧
          Holds s U₂ v₀ ∧ Holds s U₃ v₁ ∧
          Stage s.P s.L s.W D₀ Y (window s.P c₀) v₀ ∧
          Stage s.P s.L s.W D₁ Z (window s.P c₁) v₁ ∧
          Seen s Y c₀ v₀ ∧ Seen s Z c₁ v₁

variable {p : M.obj}

theorem nearRow (s : Setting M) (num : PairNumbering M.omega I z o)
    (bank : ColumnBank M.omega s.P.a I z o e N₀)
    (chart : PhysicalChart M.omega s.P.a I z o N₀ s.P.X p)
    (kw : M.mem k M.omega) (hx : M.mem x s.P.X) :
    ∃ j : N M, IU4102.row s.R j.v x ∧ ∀ y, IU4102.row s.R j.v y → Near M.omega I z o N₀ k x y := by
  let P := s.P
  have obs : RawObservations M.omega P.a P.X P.O P.J P.S P.z P.u P.v P.t :=
    ⟨P.places,P.old,P.old_rows⟩
  suffices ∃ j, M.mem j M.omega ∧ IU4102.row s.R j x ∧ ∀ y,
      IU4102.row s.R j y → Near M.omega I z o N₀ k x y by
    obtain ⟨j,jw,r⟩ := this
    exact ⟨⟨j,jw⟩,r⟩
  refine obs.nearBasic P.H P.hw num bank chart s.basis.basic ?_ ?_ kw hx
  · intro i iw
    let n : N M := ⟨i,iw⟩
    exact ⟨⟨_,(singleWord (positiveCode n)).ok,fun y => (s.basis.single n y).1⟩,
      ⟨_,(singleWord (negativeCode n)).ok,fun y => (s.basis.single n y).2⟩⟩
  intro i j iw jw
  let l : N M := ⟨i,iw⟩
  let r : N M := ⟨j,jw⟩
  exact ⟨_,(joinWord l r).ok,s.basis.join l r⟩

theorem matchRow (s : Setting M) {c : N M}
    (raw : RawAddressData M.omega s.P.a D₀) (act : TreeAction M.omega s.P.a s.L s.W U)
    (com : Holds s U v) (row : IU4102.row s.R c.v Y)
    (st : Stage s.P s.L s.W D₀ Y (window s.P c) v) (seen : Seen s Y c v) :
    ∃ Y', Move s U D₀ Y' ∧ IU4102.row s.R c.v Y' := by
  obtain ⟨Y',hy,read⟩ := act.diagram s.P.H s.trees raw
  have move := (read _).mpr rfl
  have hx := (s.P.raw _).mpr raw
  exact ⟨Y',⟨act,raw,hy,move⟩,checked_sound s.basis s.trees act hx ((s.P.raw _).mpr hy) com move
    (certified s.trees s.basis row st hx seen)⟩

theorem Layout.Matching.orbit (b : Batch M) (num : PairNumbering M.omega I z o)
    (bank : ColumnBank M.omega s.P.a I z o e N₀)
    (chart : PhysicalChart M.omega s.P.a I z o N₀ s.P.X p)
    (fit : F.Matching I z o N₀ D₀ D₁) : F.Orbit I z o N₀ D₀ D₁ := by
  intro U₀ U₁ Y₀ Y₁ d move₀ move₁ acts dw
  obtain ⟨w₀,sh₀,com₀,cov₀⟩ := coverDigits s b num bank acts.left ⟨d,dw⟩
  obtain ⟨w₁,sh₁,com₁,cov₁⟩ := coverDigits s b num bank acts.right ⟨d,dw⟩
  obtain ⟨l,step⟩ := fit _ _ _ _ w₀ w₁ move₀ move₁ acts sh₀ sh₁ com₀ com₁
  refine ⟨_,l.ok,?_⟩
  intro Y Z hY hZ typed' near₀ near₁ pin₀ pin₁ c cw
  have yx := (s.P.raw _).mpr hY
  have zx := (s.P.raw _).mpr hZ
  obtain ⟨c₀,row₀,close₀⟩ := nearRow s num bank chart cw yx
  obtain ⟨c₁,row₁,close₁⟩ := nearRow s num bank chart cw zx
  obtain ⟨v₀,v₁,U₂,U₃,acts',pre₀,pre₁,new₀,new₁,st₀,st₁,seen₀,seen₁⟩ :=
    step Y Z yx zx typed' near₀ near₁ pin₀ pin₁ c₀ c₁ row₀ row₁
  obtain ⟨Y₂,mv₂,r₂⟩ := matchRow s move₀.source acts'.left new₀ row₀ st₀ seen₀
  obtain ⟨Y₃,mv₃,r₃⟩ := matchRow s move₁.source acts'.right new₁ row₁ st₁ seen₁
  exact ⟨U₂,U₃,Y₂,Y₃,acts',keepDigits s acts.left sh₀ com₀ cov₀ (completes_mono pre₀ new₀),
    keepDigits s acts.right sh₁ com₁ cov₁ (completes_mono pre₁ new₁),mv₂,mv₃,close₀ _ r₂,close₁ _ r₃⟩

#print axioms Layout.Matching.orbit
end IU4102Physical
