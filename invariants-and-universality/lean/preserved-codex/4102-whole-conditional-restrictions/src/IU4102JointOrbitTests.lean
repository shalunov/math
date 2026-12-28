import IU4102JointOrbitDemand
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}

variable {P' : V}

def LocalPermutation (w π : V) : Prop :=
  SlotPermutation w π ∧ ∃ b, b ∈ w ∧ ∀ m n, val π m n → ¬ m ∈ b → m = n

theorem LocalPermutation.code (H : ZF V) (hw : omega w) (per : LocalPermutation w π) :
    ∃ h, history w h ∧ FiniteLabels w h π := by
  obtain ⟨g,b,bw,fixed⟩ := per
  obtain ⟨h,gh,read⟩ := restrictGraph H (C := el b) (D := el w)
    g.1 ⟨b,fun _ => Iff.rfl⟩ ((omegaOrd H hw).1 b bw) (fun _ _ _ mn => (typed g.1 mn).2)
  refine ⟨h,⟨b,bw,gh⟩,g,?_⟩
  intro m n
  constructor
  · intro mn
    by_cases mb : m ∈ b
    · exact .inl ((read _ _).mpr ⟨mb,mn⟩)
    exact .inr ⟨fun ⟨_,me⟩ => mb (typed gh me).1,(typed g.1 mn).1,fixed _ _ mn mb⟩
  rintro (mh|⟨no,mw,rfl⟩)
  · exact ((read _ _).mp mh).2
  obtain ⟨r,mr⟩ := total g.1 mw
  have eq := fixed _ _ mr (fun mb => no (total gh mb))
  exact eq.symm ▸ mr

theorem orbitTests (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (ad : AD w) (tests : RealTests w D) :
    ∃ T, RealTests w T ∧ ∀ x, maps x w w → Passes w T x →
      ∀ π, LocalPermutation w π → ∃ y f, DigitMotion w I z o π f ∧
        ReadCoordinates w f x y ∧ Passes w D y := by
  obtain ⟨J,gj,ji⟩ := historyIndex H hw ad
  obtain ⟨A,ra⟩ := graphSpace H w w
  obtain ⟨T,gt,read⟩ := codedGraph (A := el w)
    (T := fun R => (∀ x, x ∈ R → maps x w w) ∧ RealOpen w R ∧ RealDense w R) H
    ⟨w,fun _ => Iff.rfl⟩ (fun n R => ∀ x, x ∈ R ↔ OrbitDemand w I z o J D n x)
    (.all (iffF (.mem 0 1) (orbitDemandF 3 4 5 6 7 8 2 0)))
    (push w (push I (push z (push o (push J fun _ => D)))))
    (by intros; simp only [sat,push,iffS,orbitDemandS])
    (by
      intro n nw
      obtain ⟨R,rs⟩ := sep H A (OrbitDemand w I z o J D n)
        (orbitDemandF 1 2 3 4 5 6 7 0)
        (push w (push I (push z (push o (push J (push D fun _ => n))))))
        (by intro; simp only [orbitDemandS,push])
      have exact' : ∀ x, x ∈ R ↔ OrbitDemand w I z o J D n x := fun x =>
        (rs _).trans (and_iff_right_of_imp fun gd => (ra _).mpr gd.1)
      exact ⟨R,⟨fun _ xr => ((exact' _).mp xr).1,orbitDense H hw num ji tests nw exact'⟩,
        fun S => ⟨fun s => ext H fun x => (s x).trans (exact' _).symm,fun e => e.symm ▸ exact'⟩⟩)
  refine ⟨T,gt,?_⟩
  intro x gx pass π per
  obtain ⟨h,hh,ph⟩ := per.code H hw
  obtain ⟨d,hd⟩ := total gj hh
  obtain ⟨f,pf,fi⟩ := digitMotion H hw num per.1
  obtain ⟨p,op,proj⟩ := coordinateProjection H hw pf.1 fi
  obtain ⟨y,xy⟩ := total op.fn gx
  refine ⟨y,f,pf,((proj _ _).mp xy).2,?_⟩
  intro t tw
  obtain ⟨n,nw,dt⟩ := num.encode d t (typed gj hd).2 tw
  obtain ⟨R,nr,xr⟩ := pass _ nw
  obtain ⟨y',xy',ok⟩ := ((((read _ _).mp nr).2 _).mp xr).2 t f ⟨d,h,π,dt,hd,ph,pf⟩
  cases unique op.fn xy ((proj _ _).mpr ⟨gx,xy'⟩)
  exact ok


end IU4102.Native
