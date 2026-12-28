import IU11121RowsSampleTail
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

theorem aligned_tail (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (mf : V.Map f V.omega A)
    (steps : ∀ a b : Iℕ V, a ≤ b → Aligned V κ Φ N car
      (V.app f a.val) (V.app f b.val) a.val b.val) :
    ∃ q, InternalTree.Condition V.toSets κ Φ N q ∧ ExactTail V f q := by
  obtain ⟨r,r₀,_,_⟩ := steps 0 0 le_rfl
  apply exact_prepared std sc (car:=car) (r:=r)
  refine ⟨⟨_,mf⟩,?_⟩
  intro i
  obtain ⟨s,s₀,u,_⟩ := steps 0 i (ProductSpace.N.nonneg i)
  obtain rfl := (ready_iff.mp r₀).root (ready_iff.mp s₀)
  refine ⟨ready_iff.mp u,?_⟩
  intro j mj
  exact (steps ⟨j,V.omega_ord.1 _ i.num _ mj⟩ i (ProductSpace.N.lt.mpr mj).le).choose_spec.2.2

theorem named_tail (P : Presentation O) (g₀ : Generic O G₀) {Φ N car : g₀.Domain}
    (sc : Scale (extension P g₀).toSets Φ N)
    (mf : V.Map f V.omega A)
    (steps : ∀ a b : Iℕ V, a ≤ b → Aligned (extension P g₀) κ Φ N car
      (g₀.name (V.app f a.val)) (g₀.name (V.app f b.val))
      (check P g₀ a.val) (check P g₀ b.val)) :
    ∃ q, InternalTree.Condition (extension P g₀).toSets κ Φ N q ∧
      ∀ z, g₀.mem z q ↔ ∃ i : Iℕ V, ∀ j : Iℕ V, i ≤ j → g₀.mem z (g₀.name (V.app f j.val)) := by
  let W := extension P g₀
  let u := check P g₀
  have bc := ground_change P g₀
  obtain ⟨y,r,my,ev⟩ := evaluate_sequence P g₀ mf
  rw [bc.omega] at my
  have loc (a : Iℕ W) : ∃ i : Iℕ V, u i.val = a.val := by
    obtain ⟨m,mm,e⟩ := bc.naturals a.num
    exact ⟨⟨m,mm⟩,e⟩
  let liftN (i : Iℕ V) : Iℕ W := ⟨u i.val,(bc.nat _).mpr i.num⟩
  have align (a b : Iℕ W) (le : a ≤ b) :
      Aligned W κ Φ N car (W.app y a.val) (W.app y b.val) a.val b.val := by
    obtain ⟨i,ei⟩ := loc a
    obtain ⟨j,ej⟩ := loc b
    have s := ProductSpace.N.sub.mp le
    rw [← ei,← ej] at s ⊢
    rw [ev _ i.num,ev _ j.num]
    exact steps i j (ProductSpace.N.sub.mpr ((bc.sub _ _).mp s))
  obtain ⟨q,cq,tail⟩ := aligned_tail (normalized _ _) sc my align
  refine ⟨q,cq,?_⟩
  intro z
  refine (tail z).trans ⟨?_,?_⟩
  · rintro ⟨a,m⟩
    obtain ⟨i,ei⟩ := loc a
    refine ⟨i,?_⟩
    intro j le
    rw [← ev _ j.num]
    apply m (liftN j)
    exact ProductSpace.N.sub.mpr (ei ▸ (bc.sub _ _).mpr (ProductSpace.N.sub.mp le))
  rintro ⟨i,m⟩
  refine ⟨liftN i,?_⟩
  intro b le
  obtain ⟨j,ej⟩ := loc b
  rw [← ej,ev _ j.num]
  have sub := ProductSpace.N.sub.mp le
  rw [← ej] at sub
  exact m j (ProductSpace.N.sub.mpr ((bc.sub _ _).mp sub))

end
end IU11121.Spectra.FreshRows
