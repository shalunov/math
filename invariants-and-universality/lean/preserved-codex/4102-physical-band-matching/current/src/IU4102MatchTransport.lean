import IU4102MatchPacking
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


theorem pullComponents (H : ZF V) (w u D : V) :
    ∃ A : V, ∀ n r, n ∈ w → maps r w w → (row A n r ↔ ∃ s, val u r s ∧ row D n s) := by
  obtain ⟨R,rs⟩ := graphSpace H w w
  obtain ⟨A,gA,read⟩ := codedGraph (A := el w) (T := fun _ => True) H ⟨w,fun _ => Iff.rfl⟩
    (fun n T => ∀ r, r ∈ T ↔ maps r w w ∧ ∃ s, val u r s ∧ row D n s)
    (.all (iffF (.mem 0 1) (both (mapsF 0 3 3) (ex (both (valF 5 1 0) (rowF 6 3 0))))))
    (push w (push u (fun _ => D))) (by intros; simp only [sat,iffS,andS,exS,mapsS,valS,rowS,push])
    (by
      intro n _
      obtain ⟨T,rt⟩ := sep H R (fun r => ∃ s, val u r s ∧ row D n s)
        (ex (both (valF 2 1 0) (rowF 3 4 0))) (push u (push D (fun _ => n)))
        (by intro; simp only [exS,andS,valS,rowS,push])
      have eq (r : V) := (rt r).trans (and_congr (rs r) Iff.rfl)
      exact ⟨T,True.intro,fun U => ⟨fun h' => ext H fun r => (h' r).trans (eq r).symm,
        fun e' => e'.symm ▸ eq⟩⟩)
  refine ⟨A,?_⟩
  intro n r nw gr
  constructor
  · rintro ⟨T,nt,rt⟩
    exact ((((read _ _).mp nt).2 r).mp rt).2
  intro yes
  obtain ⟨T,nt⟩ := total gA nw
  exact ⟨T,nt,(((read _ _).mp nt).2 r).mpr ⟨gr,yes⟩⟩

theorem TreeAction.pack (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (prod : StreamProduct w u v) (per : TreeAction w a L W U) :
    ∃ b, maps b w w ∧ ActionPair w N u v U b := by
  obtain ⟨R,rev,law⟩ := per.inverse H
  obtain ⟨x,fwd⟩ := per.toSlotBank.tape H num bank
  obtain ⟨y,back⟩ := rev.toSlotBank.tape H num bank
  obtain ⟨b,bx,by'⟩ := prod.pair _ _ fwd.1 back.1
  exact ⟨b,(typed prod.fst bx).1,R,x,y,bx,by',law,fwd,back⟩

theorem ActionPair.stable (H : ZF V) (hw : omega w)
    (prod : StreamProduct w u v) (old : ActionPair w N u v U b)
    (new' : ActionPair w N u v U' c) (dw : d ∈ w)
    (gr : Grows w a L W S U T U') (hold : HoldsSlots N S U d) : SameWord b c d := by
  obtain ⟨R,x,y,bx,by',rev,ax,ay⟩ := old
  obtain ⟨R',x',y',cx,cy,rev',ax',ay'⟩ := new'
  apply (prod.prefixEq _ _ _ _ _ _ _ bx by' cx cy dw).mpr
  have sub := (omegaOrd H hw).1 d dw
  refine ⟨ax.stable ax' sub (fun _ _ _ _ mb bd => gr.2.2.2 _ _ _ (hold _ _ _ mb bd).1),
    ay.stable ay' sub ?_⟩
  intro i m l n ml ld mn
  obtain ⟨k,sk,km⟩ := (hold _ _ _ ml ld).2
  have nm := (rev _ _ _).mp mn
  have equal : k = n := by
    have eq₀ : rel R i m k := (rev _ _ _).mpr km
    have eq₁ := (ay.2 _ _).mpr ⟨sub _ ld,.inl ⟨i,m,ml,eq₀⟩⟩
    have eq₂ := (ay.2 _ _).mpr ⟨sub _ ld,.inl ⟨i,m,ml,mn⟩⟩
    exact unique ay.1 eq₁ eq₂
  subst k
  exact (rev' _ _ _).mpr (gr.2.2.2 _ _ _ sk nm)


end IU4102.Native
