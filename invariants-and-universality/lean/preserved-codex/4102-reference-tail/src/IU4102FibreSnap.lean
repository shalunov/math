import IU4102RichDiagrams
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


def SnapDigit (w I z o N x y j d : V) : Prop :=
  (DigitProfile w I z o N x y j ∧ val y j d) ∨ (¬ DigitProfile w I z o N x y j ∧ val x j d)

def snapDigitF (w I z o N x y j d : Nat) : F :=
  alt (both (digitProfileF w I z o N x y j) (valF y j d))
    (both (.imp (digitProfileF w I z o N x y j) .bot) (valF x j d))

theorem snapDigitS (s : Nat → V) (w I z o N x y j d : Nat) :
    sat (snapDigitF w I z o N x y j d) s ↔
      SnapDigit (s w) (s I) (s z) (s o) (s N) (s x) (s y) (s j) (s d) := by
  simp only [snapDigitF,SnapDigit,orS,andS,digitProfileS,valS,Not,sat]

def Snap (w I z o N x y r : V) : Prop :=
  maps r w w ∧ ∀ j d, val r j d ↔ j ∈ w ∧ SnapDigit w I z o N x y j d

def snapF (w I z o N x y r : Nat) : F :=
  both (mapsF r w w) (.all (.all (iffF (valF (r+2) 1 0) (both (.mem 1 (w+2))
    (snapDigitF (w+2) (I+2) (z+2) (o+2) (N+2) (x+2) (y+2) 1 0)))))

theorem snapS (s : Nat → V) (w I z o N x y r : Nat) :
    sat (snapF w I z o N x y r) s ↔
      Snap (s w) (s I) (s z) (s o) (s N) (s x) (s y) (s r) := by
  simp only [snapF,Snap,andS,mapsS,sat,iffS,valS,snapDigitS,push]

theorem snapExists (H : ZF V) (gx : maps x w w) (gy : maps y w w) (I z o N : V) :
    ∃ r, maps r w w ∧ ∀ t, Snap w I z o N x y t ↔ t = r := by
  obtain ⟨r,gr,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (SnapDigit w I z o N x y) (snapDigitF 2 3 4 5 6 7 8 1 0) (push w (push I (push z (push o (push N (push x (fun _ => y)))))))
    (by intros; simp only [snapDigitS,push]) (by
      intro j jw
      by_cases same : DigitProfile w I z o N x y j
      · obtain ⟨u,ju⟩ := total gy jw
        exact ⟨u,(typed gy ju).2,fun d => ⟨fun test => unique gy
          (test.resolve_right fun bad => bad.1 same).2 ju,fun eq => .inl ⟨same,eq.symm ▸ ju⟩⟩⟩
      obtain ⟨u,ju⟩ := total gx jw
      exact ⟨u,(typed gx ju).2,fun d => ⟨fun test => unique gx
        (test.resolve_left fun bad => same bad.1).2 ju,fun eq => .inr ⟨same,eq.symm ▸ ju⟩⟩⟩)
  have ok : Snap w I z o N x y r := ⟨gr,read⟩
  exact ⟨r,gr,fun t => ⟨fun h' => graphValUnique H h'.1 gr fun j d =>
    (h'.2 j d).trans (read j d).symm,fun eq => eq.symm ▸ ok⟩⟩

structure SnapMap (w I z o N x g : V) : Prop where
  fn : graph g (fun r => maps r w w) (fun r => maps r w w)
  read : ∀ y r, val g y r ↔ maps y w w ∧ Snap w I z o N x y r

theorem snapMap (H : ZF V) (gx : maps x w w) (I z o N : V) :
    ∃ g, SnapMap w I z o N x g := by
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨g,gg,rg⟩ := codedGraph (A := fun r => maps r w w) (T := fun r => maps r w w) H
    ⟨X,hX⟩ (Snap w I z o N x) (snapF 2 3 4 5 6 7 1 0) (push w (push I (push z (push o (push N (fun _ => x))))))
    (by intros; simp only [snapS,push]) (fun _ gy => snapExists H gx gy I z o N)
  exact ⟨g,gg,rg⟩

theorem Snap.pass (sn : Snap w I z o N x y r) (jw : j ∈ w)
    (ok : DigitProfile w I z o N x y j) (d : V) : val r j d ↔ val y j d :=
  ⟨fun jd => (((sn.2 j d).mp jd).2.resolve_right fun bad => bad.1 ok).2,
    fun jd => (sn.2 j d).mpr ⟨jw,.inl ⟨ok,jd⟩⟩⟩

theorem Snap.reset (sn : Snap w I z o N x y r) (jw : j ∈ w)
    (bad : ¬ DigitProfile w I z o N x y j) (d : V) : val r j d ↔ val x j d :=
  ⟨fun jd => (((sn.2 j d).mp jd).2.resolve_left fun ok => bad ok.1).2,
    fun jd => (sn.2 j d).mpr ⟨jw,.inr ⟨bad,jd⟩⟩⟩

theorem Snap.profile (sn : Snap w I z o N x y r) (jw : j ∈ w) :
    DigitProfile w I z o N x r j := by
  by_cases ok : DigitProfile w I z o N x y j
  · exact ok.trans (digitProfileOfVal (fun d => (sn.pass jw ok d).symm))
  exact (digitProfileOfVal (sn.reset jw ok)).symm

theorem Snap.continuous (sn : Snap w I z o N x y r) (sn' : Snap w I z o N x t s)
    (kw : sub k w) (eq : SameWord y t k) : SameWord r s k := by
  intro j d jk
  have jw := kw j jk
  have step : DigitProfile w I z o N y t j := digitProfileOfVal (fun u => eq j u jk)
  by_cases ok : DigitProfile w I z o N x y j
  · exact (sn.pass jw ok d).trans ((eq j d jk).trans (sn'.pass jw (ok.trans step) d).symm)
  exact (sn.reset jw ok d).trans (sn'.reset jw (fun h' => ok (h'.trans step.symm)) d).symm

end IU4102.Native
