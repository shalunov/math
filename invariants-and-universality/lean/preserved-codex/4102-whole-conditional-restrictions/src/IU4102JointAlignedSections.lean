import IU4102JointJointWires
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

set_option maxHeartbeats 1400000 in
theorem StreamProduct.alignedSections (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (ad : AD w)
    (prod : StreamProduct w u v) (lh : maps h₀ w w) (li : inj h₀) (rh : maps h₁ w w) (ri : inj h₁)
    (apart : ApartRows h₀ h₁) (k : V) (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ r, maps r w w → Passes w A r →
      AlignedWitness w I z o N k h₀ h₁ u v D r := by
  obtain ⟨R,hr⟩ := graphSpace H w w
  obtain ⟨Z,hz⟩ := sep H R (fun r => ¬ AlignedWitness w I z o N k h₀ h₁ u v D r)
    (.imp (alignedWitnessF 1 2 3 4 5 6 7 8 9 10 11 0) .bot)
    (push w (push I (push z (push o (push N (push k (push h₀ (push h₁ (push u (push v fun _ => D))))))))))
    (by intro; simp only [sat,alignedWitnessS,Not,push])
  rcases windowOrResidual H hw ad Z with ⟨r₀,d₀,gr₀,dw,T,gt,no⟩|⟨T,gt,yes⟩
  · obtain ⟨x₀,rx₀⟩ := total prod.fst gr₀
    obtain ⟨y₀,ry₀⟩ := total prod.snd gr₀
    obtain ⟨M',ms⟩ := labelMask H w I z o N k h₀
    obtain ⟨_,mix⟩ := splicer H prod M'
    obtain ⟨A,ga,section'⟩ := mix.goodSections H hw ad tests
    obtain ⟨B,gb,get⟩ := residualWire H hw num bank ad lh li k ga
    obtain ⟨C,gc,slice⟩ := prod.sections H hw ad gt
    obtain ⟨J,gj,pc⟩ := intersectTests H hw gb gc
    obtain ⟨x,gx,sx,px⟩ := passInWord H hw ad gj (typed prod.fst rx₀).2 dw
    obtain ⟨pb,pc'⟩ := (pc x).mp px
    obtain ⟨a',ga',pa,ax⟩ := get x gx pb
    obtain ⟨M,gm,pass⟩ := section' a' ga' pa
    obtain ⟨B',gb',get'⟩ := residualWire H hw num bank ad rh ri k gm
    obtain ⟨C',gc',slice'⟩ := slice x gx pc'
    obtain ⟨J',gj',pj⟩ := intersectTests H hw gb' gc'
    obtain ⟨y,gy,sy,py⟩ := passInWord H hw ad gj' (typed prod.snd ry₀).2 dw
    obtain ⟨pb',pc''⟩ := (pj y).mp py
    obtain ⟨b',gb'',pm,by'⟩ := get' y gy pb'
    obtain ⟨b,gb''',read⟩ := fixedHead H ga' M' gb''
    have cut := (read b).mpr rfl
    obtain ⟨r,rx,ry⟩ := prod.pair x y gx gy
    have old := (prod.prefixEq _ _ _ _ _ _ _ rx₀ ry₀ rx ry dw).mpr ⟨sx,sy⟩
    have bad := no _ (typed prod.fst rx).1 old ((slice' r y rx ry).mp pc'')
    exact (((hz r).mp bad).2 ⟨x,y,b,rx,ry,gb''',pass b' b gb'' pm cut,
      ax.left ms cut,by'.right num apart ms cut⟩).elim
  exact ⟨T,gt,fun r gr pr => Classical.byContradiction fun bad =>
    yes r gr pr ((hz r).mpr ⟨(hr _).mpr gr,bad⟩)⟩

end IU4102.Native
