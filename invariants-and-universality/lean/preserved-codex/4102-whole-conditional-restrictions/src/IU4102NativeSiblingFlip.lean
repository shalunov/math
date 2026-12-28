import IU4102LockLift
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



theorem siblingPermutationAction (H : ZF V) (trees : AddressTrees w a L W)
    (ka : k ∈ a) (per : SlotPermutation w σ)
    (sib : ∀ m n, val σ m n → Siblings w a L W k m n) :
    ∃ U, TreeAction w a L W U ∧
      (∀ l r t, l ∈ k → rel U l r t → r = t) ∧
      (∀ r t, rel U k r t ↔ val σ r t) ∧
      ∀ l r t d, l ∉ k → l ≠ k → rel U l r t →
        FreeSlot a L W l r d → FreeSlot a L W l t d := by
  obtain ⟨i,ki⟩ := adjunction H k k
  have ia : sub i a := fun j ji => ((ki j).mp ji).elim (trees.height.1 k ka j) (fun eq => eq.symm ▸ ka)
  obtain ⟨U,base,id'⟩ := identityAction H w i L W
  obtain ⟨T,spec⟩ := changeAtExists H (graphWiden base.family (D := fun _ => True) (fun _ _ => trivial)) k σ
  have ch := (spec T).mpr rfl
  have bank : SlotBank w i T := by
    refine ⟨retype ch.1 ?_⟩
    intro j f jf
    rcases ((ch.2 j f).mp jf).2 with ⟨_,rfl⟩|⟨_,uf⟩
    · exact per
    exact (typed base.family uf).2
  have same {j r t : V} (ne : j ≠ k) (rt : rel T j r t) : r = t := by
    obtain ⟨f,jf,rf⟩ := rt
    have uf := (((ch.2 j f).mp jf).2.resolve_left (fun h' => ne h'.1)).2
    exact id' j r t ⟨f,uf,rf⟩
  have atK {r t : V} : rel T k r t ↔ val σ r t :=
    bank.readAt ((ch.2 k σ).mpr ⟨succMem ki,.inl ⟨rfl,rfl⟩⟩)
  have law : BankParentLaw w a L W T := by
    intro j l r t b d rt bd
    by_cases lj : l ∈ j
    · have lk : l ∈ k := by
        rcases (ki j).mp (bank.types rt).1 with jk|rfl
        · exact (ordMember trees.height ka).1 j jk l lj
        exact lj
      have ne : l ≠ k := by intro eq; subst l; exact noSelfMem H k lk
      cases same ne bd
      by_cases jk : j = k
      · subst j
        exact sib r t (atK.mp rt) l b
      cases same jk rt
      exact Iff.rfl
    exact iff_of_false (fun p' => lj (trees.parentType p').1) (fun p' => lj (trees.parentType p').1)
  obtain ⟨V',act,keep,above⟩ :=
    extendSlotBank H trees (succOrd (ordMember trees.height ka) ki) ia bank law
  refine ⟨V',act,?_,fun r t => (keep k (succMem ki) r t).symm.trans atK,?_⟩
  · intro j r t jk rt
    have ne : j ≠ k := by intro eq; subst j; exact noSelfMem H k jk
    exact same ne ((keep j ((ki j).mpr (.inl jk)) r t).mpr rt)
  intro j r t d jk ne
  exact above j r t d (fun ji => ne (((ki j).mp ji).resolve_left jk))

theorem SharedLabels.siblingFlip (H : ZF V) (hw : omega w) (sh : SharedLabels w a L W k c priv₀)
    (bw : b ∈ w) :
    ∃ σ d, SlotPermutation w σ ∧ d ∈ w ∧
      (∀ x y, val σ x y → x ∈ b → x = y) ∧
      (∀ x y, val σ x y → Siblings w a L W k x y) ∧
      ∀ x y, val σ x y → x ∉ d → ¬ Incident c x → Incident c y := by
  obtain ⟨σ,gσ,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (Flip c b)
    (alt (swapEdgeF 2 3 1 0) (alt (swapEdgeF 2 3 0 1)
      (both (.imp (ex (swapEdgeF 3 4 2 0)) .bot)
        (both (.imp (ex (swapEdgeF 3 4 0 2)) .bot) (.eq 1 0)))))
    (push c fun _ => b) (by intros; simp only [orS,andS,swapEdgeS,sat,exS,Flip,Not,push])
    (by
      intro x xw
      have exists' : ∃ y, y ∈ w ∧ Flip c b x y := by
        by_cases h : ∃ y, SwapEdge c b x y
        · obtain ⟨y,xy⟩ := h
          exact ⟨y,(typed sh.labels xy.2.2.2).2,.inl xy⟩
        by_cases g : ∃ y, SwapEdge c b y x
        · obtain ⟨y,yx⟩ := g
          exact ⟨y,(typed sh.labels yx.2.2.2).1,.inr (.inl yx)⟩
        exact ⟨x,xw,.inr (.inr ⟨h,g,rfl⟩)⟩
      obtain ⟨y,yw,xy⟩ := exists'
      exact ⟨y,yw,fun z => ⟨fun xz => xz.uniqueAt sh xy,fun eq => eq.symm ▸ xy⟩⟩)
  obtain ⟨t,tw,back⟩ := reverseBound H hw sh.labels sh.single bw
  obtain ⟨d,dw,bd,td⟩ := jointLength H hw bw tw
  refine ⟨σ,d,⟨gσ,?_,?_⟩,dw,?_,?_,?_⟩
  · intro x y z xz yz
    exact ((read x z).mp xz).2.symm.uniqueAt sh ((read y z).mp yz).2.symm
  · intro x xw
    obtain ⟨y,xy⟩ := total gσ xw
    exact ⟨y,(read y x).mpr ⟨(typed gσ xy).2,((read x y).mp xy).2.symm⟩⟩
  · intro x y xy xb
    rcases ((read _ _).mp xy).2 with h|h|h
    · exact (h.2.1 xb).elim
    · exact (h.2.2.1 xb).elim
    exact h.2.2
  · intro x y xy
    rcases ((read x y).mp xy).2 with h|h|h
    · exact sh.parent _ _ h.2.2.2
    · exact (sh.parent _ _ h.2.2.2).symm
    exact h.2.2 ▸ Siblings.refl
  intro x y xy xd priv
  obtain ⟨z,xz⟩ := total sh.labels (typed gσ xy).1
  have fz : Flip c b x z :=
    .inl ⟨priv,fun xb => xd (bd _ xb),fun zb => xd (td _ (back _ _ xz zb)),xz⟩
  exact fz.uniqueAt sh ((read _ _).mp xy).2 ▸ (show Incident c z from ⟨x,xz⟩)


theorem MarkBank.siblingSwitch (H : ZF V) (trees : AddressTrees w a L W)
    (ki : succ k i) (ia : i ∈ a)
    (sh : SharedLabels w a L W k c priv₀) (bk : MarkBank w a L W S) :
    ∃ U d, TreeAction w a L W U ∧ d ∈ w ∧
      (∀ l x y, l ∈ k → rel U l x y → x = y) ∧
      (∀ j x y, row S j x → rel U j x y → x = y) ∧
      ∀ x y, rel U k x y → x ∉ d → ¬ Incident c x → Incident c y := by
  obtain ⟨b,bw,bound⟩ := bk.2
  obtain ⟨σ,d,perm,dw,fix,sib,send⟩ := sh.siblingFlip H trees.nats bw
  obtain ⟨U,act,low,atK,above⟩ := siblingPermutationAction H trees
    (trees.height.1 _ ia _ (succMem ki)) perm sib
  refine ⟨U,d,act,dw,low,?_,fun _ _ xy => send _ _ ((atK _ _).mp xy)⟩
  intro j x y jx xy
  refine act.anchor H trees bk.1 (i := i) ?_ ?_ jx xy
  · intro l x y li lx xy
    rcases (ki l).mp li with lk|rfl
    · exact low _ _ _ lk xy
    exact fix _ _ ((atK _ _).mp xy) (bound _ _ lx)
  intro l x y q li xy slot
  apply above l x y q (fun lk => li ((ki l).mpr (.inl lk)))
    (fun lk => li ((ki l).mpr (.inr lk))) xy slot

#print axioms siblingPermutationAction
#print axioms SharedLabels.siblingFlip
#print axioms MarkBank.siblingSwitch
end IU4102.Native
