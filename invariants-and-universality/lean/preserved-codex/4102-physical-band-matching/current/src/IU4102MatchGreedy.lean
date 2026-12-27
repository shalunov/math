import IU4102MatchJoint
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

def AllowsDigit (P h i m : V) : Prop := ∃ y, y ∈ P ∧ SameWord h y i ∧ val y i m

def GreedyDigit (w P r i h m : V) : Prop :=
  m ∈ w ∧ ((val r i m ∧ AllowsDigit P h i m) ∨
    ((¬ ∃ n, val r i n ∧ AllowsDigit P h i n) ∧
      ((AllowsDigit P h i m ∧ ∀ n, n ∈ m → ¬ AllowsDigit P h i n) ∨
        ((¬ ∃ n, n ∈ w ∧ AllowsDigit P h i n) ∧ m = i))))

def allowsDigitF (P h i m : Nat) : F :=
  ex (both (.mem 0 (P+1)) (both (internalSameWordF (h+1) 0 (i+1)) (valF 0 (i+1) (m+1))))

theorem allowsDigitS (s : Nat → V) (P h i m : Nat) :
    sat (allowsDigitF P h i m) s ↔ AllowsDigit (s P) (s h) (s i) (s m) := by
  simp only [allowsDigitF,AllowsDigit,exS,andS,sat,internalSameWordS,valS,push]

def greedyDigitF (w P r i h m : Nat) : F :=
  both (.mem m w) (alt (both (valF r i m) (allowsDigitF P h i m))
    (both (.imp (ex (both (valF (r+1) (i+1) 0) (allowsDigitF (P+1) (h+1) (i+1) 0))) .bot)
      (alt (both (allowsDigitF P h i m) (.all (.imp (.mem 0 (m+1))
        (.imp (allowsDigitF (P+1) (h+1) (i+1) 0) .bot))))
        (both (.imp (ex (both (.mem 0 (w+1)) (allowsDigitF (P+1) (h+1) (i+1) 0))) .bot)
          (.eq m i)))))

theorem greedyDigitS (s : Nat → V) (w P r i h m : Nat) :
    sat (greedyDigitF w P r i h m) s ↔ GreedyDigit (s w) (s P) (s r) (s i) (s h) (s m) := by
  simp only [greedyDigitF,GreedyDigit,andS,orS,valS,allowsDigitS,exS,sat,push,Not]

theorem greedyStep (H : ZF V) (hw : omega w) (P : V) (gr : maps r w w) :
    stepFn (GreedyDigit w P r) w w := by
  intro i iw h _
  by_cases accept : ∃ n, val r i n ∧ AllowsDigit P h i n
  · obtain ⟨n,rn,ok⟩ := accept
    refine ⟨n,(typed gr rn).2,fun m mw => ⟨fun a =>
      unique gr (a.2.resolve_right (fun bad => bad.1 ⟨n,rn,ok⟩)).1 rn,?_⟩⟩
    rintro rfl
    exact ⟨mw,.inl ⟨rn,ok⟩⟩
  by_cases active : ∃ n, n ∈ w ∧ AllowsDigit P h i n
  · obtain ⟨n,nw,ok,min'⟩ := firstExists H (omegaOrd H hw) (AllowsDigit P h i)
      (allowsDigitF 1 2 3 0) (push P (push h fun _ => i))
      (by intro; simp only [allowsDigitS,push]) active
    refine ⟨n,nw,fun m mw => ⟨?_,fun eq => eq.symm ▸
      (show GreedyDigit w P r i h n from ⟨nw,.inr ⟨accept,.inl ⟨ok,min'⟩⟩⟩)⟩⟩
    intro a
    have yes := ((a.2.resolve_left fun p => accept ⟨m,p⟩).2.resolve_right fun p => p.1 active)
    rcases comparable H (omegaOrd H hw) mw nw with (mn|eq)|nm
    · exact (min' m mn yes.1).elim
    · exact eq
    exact (yes.2 n nm ok).elim
  refine ⟨i,iw,fun m mw => ⟨?_,fun eq => ⟨mw,.inr ⟨accept,.inr ⟨active,eq⟩⟩⟩⟩⟩
  intro a
  exact (((a.2.resolve_left fun p => accept ⟨m,p⟩).2.resolve_left fun p => active ⟨m,mw,p.1⟩)).2

def GreedyRun (w P r y : V) : Prop :=
  maps y w w ∧ ∀ i, i ∈ w → ∀ m, val y i m → GreedyDigit w P r i y m

def greedyRunF (w P r y : Nat) : F :=
  both (mapsF y w w) (.all (.imp (.mem 0 (w+1)) (.all (.imp (valF (y+2) 1 0)
    (greedyDigitF (w+2) (P+2) (r+2) 1 (y+2) 0)))))

theorem greedyRunS (s : Nat → V) (w P r y : Nat) :
    sat (greedyRunF w P r y) s ↔ GreedyRun (s w) (s P) (s r) (s y) := by
  simp only [greedyRunF,GreedyRun,andS,mapsS,sat,valS,greedyDigitS,push]

theorem GreedyDigit.transport (heads : SameWord h g i) (eq : ∀ m, val r i m ↔ val s i m)
    (old : GreedyDigit w P r i h m) : GreedyDigit w P s i g m := by
  have same (n : V) : AllowsDigit P h i n ↔ AllowsDigit P g i n := by
    constructor
    · rintro ⟨y,yp,hy,yn⟩
      exact ⟨y,yp,heads.symm.trans hy,yn⟩
    rintro ⟨y,yp,gy,yn⟩
    exact ⟨y,yp,heads.trans gy,yn⟩
  unfold GreedyDigit at *
  simp only [same,eq] at old
  exact old

theorem greedyRun (H : ZF V) (hw : omega w) (P : V) (gr : maps r w w) :
    ∃ y, GreedyRun w P r y := by
  obtain ⟨y,gy,run⟩ := play H (omegaOrd H hw) (GreedyDigit w P r) (greedyDigitF 3 4 5 2 1 0)
    (push w (push P (fun _ => r))) (by intros; simp only [greedyDigitS,push])
    (greedyStep H hw P gr)
  refine ⟨y,gy,?_⟩
  intro i iw m ym
  obtain ⟨h,ph⟩ := pastExists H y i
  exact (run i iw h ph m ym).transport (fun _ _ ni => (valPast ph).trans (and_iff_right ni))
    (fun _ => Iff.rfl)


end IU4102.Native
