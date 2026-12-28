import IU4102JointOnSplit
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

def SeenProfile (w I z o k h D y : V) : Prop :=
  ∀ m b n x l, val h m b → rel D k m x → n ∈ w → FirstNumber w I z o b n l →
    (ColumnZero k x n ↔ VacantDigit y l) ∧ (lim k → ∀ v, val x n v ↔ val y l v)

theorem LabelRead.seenProfile (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (gh : maps h w w) (read : LabelRead w I z o k h D y) :
    SeenProfile w I z o k h D y :=
  fun _ _ _ _ _ mb mx nw key => key.aligned H hw num (typed gh mb).2 nw (read _ _ _ mb mx)

theorem TrialCell.eqOfProfile (H : ZF V)
    (left : TrialCell w I z o d k p x) (right' : TrialCell w I z o t k p y)
    (profile : ∀ n, n ∈ w → (ColumnZero k x n ↔ ColumnZero k y n) ∧
      (lim k → ∀ v, val x n v ↔ val y n v)) : x = y := by
  rcases left with ⟨zk,L⟩ | ⟨⟨j,jk⟩,L⟩ | ⟨lk,L⟩
  · have R : TrialReal w I z o t p y := by
      rcases right' with ⟨_,r⟩ | ⟨⟨j,jk⟩,_⟩ | ⟨lk,_⟩
      · exact r
      · exact (zk j (succMem jk)).elim
      exact (lk.1 zk).elim
    have zero (n : V) (nw : n ∈ w) : ZeroTrial w I z o d p n ↔ ZeroTrial w I z o t p n :=
      ((show TrialCell w I z o d k p x from .inl ⟨zk,L⟩).zero nw).symm.trans
        ((profile n nw).1.trans (right'.zero nw))
    apply graphValUnique H L.1 R.1
    intro n v
    rw [L.2 n v, R.2 n v]
    by_cases nw : n ∈ w
    · simp only [TrialBit, zero n nw]
    · simp [nw]
  · have R := right'.atStep jk
    apply ext H
    intro n
    rw [L n, R n]
    refine and_congr_right fun nw => ?_
    exact ((show TrialCell w I z o d k p x from .inr (.inl ⟨⟨j,jk⟩,L⟩)).zero nw).symm.trans
      ((profile n nw).1.trans (right'.zero nw))
  · have R := right'.atLimit lk
    apply graphValUnique H L.1 R.1
    intro n v
    by_cases nw : n ∈ w
    · exact (profile n nw).2 lk v
    exact iff_of_false (fun nv => nw (typed L.1 nv).1) (fun nv => nw (typed R.1 nv).1)

theorem SeenProfile.read (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (chart : PhysicalChart w a I z o N X p) (ka : k ∈ a)
    (gh : maps h w w) (dx : D ∈ X) (gy : maps y w w)
    (seen : SeenProfile w I z o k h D y) : LabelRead w I z o k h D y := by
  obtain ⟨u,split⟩ := splitChart H hw num chart.space dx k gh
  obtain ⟨Y,yp⟩ := total split.chart gy
  intro m b x mb mx
  obtain ⟨v,mv⟩ := ((chart.space _).mp (typed split.chart yp).2).cellAt ka (typed gh mb).1
  have cel := (split.atSlot ka yp mb).mp mv
  have raw := (chart.space _).mp dx
  -- Build a trial directly from the complete observed profile.
  rcases mx with ⟨F',kf,mx⟩
  have shape := (typed (raw.roster kf) mx).2
  have label : TrialCell w I z o y k b x := by
    by_cases zk : void k
    · have gx := shape.1 zk
      refine .inl ⟨zk,graphWiden gx (fun _ _ => trivial),?_⟩
      intro n r
      by_cases nw : n ∈ w
      · obtain ⟨l,_,pick⟩ := firstNumber H hw num (typed gh mb).2 nw
        have key := (pick l).mpr rfl
        have zero : (∃ v, val x n v ∧ void v) ↔ ZeroTrial w I z o y b n := by
          have q := (seen m b n x l mb ⟨F',kf,mx⟩ nw key).1
          have z0 : (∃ v, val x n v ∧ void v) ↔ ColumnZero k x n := by
            refine ⟨fun h => .inl ⟨.inl zk,h⟩,?_⟩
            rintro (⟨_,h⟩|⟨⟨j,jk⟩,_⟩)
            · exact h
            exact (zk j (succMem jk)).elim
          have align := key.aligned H hw num (typed gh mb).2 nw cel
          exact z0.trans (q.trans (align.1.symm.trans (cel.zero nw)))
        refine ⟨fun nr => ⟨nw,?_⟩,?_⟩
        · rcases (typed gx nr).2 with zr|or'
          · exact .inl ⟨zero.mp ⟨r,nr,zr⟩,zr⟩
          refine .inr ⟨?_,or'⟩
          rintro z
          obtain ⟨v,nv,zv⟩ := zero.mpr z
          cases unique gx nr nv
          obtain ⟨q,_,qr⟩ := or'
          exact zv q (succMem qr)
        rintro ⟨_,⟨z,zr⟩|⟨z,q,zq,qr⟩⟩
        · obtain ⟨v,nv,zv⟩ := zero.mpr z
          exact emptyEq H zv zr ▸ nv
        obtain ⟨v,nv⟩ := total gx nw
        rcases (typed gx nv).2 with zv|⟨u,zv,uv⟩
        · exact (z (zero.mp ⟨v,nv,zv⟩)).elim
        cases emptyEq H zv zq
        exact succEq H uv qr ▸ nv
      exact iff_of_false (fun nr => nw (typed gx nr).1) (fun nr => nw nr.1)
    by_cases succ' : ∃ j, succ j k
    · obtain ⟨j,jk⟩ := succ'
      refine .inr (.inl ⟨⟨j,jk⟩,?_⟩)
      intro n
      by_cases nw : n ∈ w
      · obtain ⟨l,_,pick⟩ := firstNumber H hw num (typed gh mb).2 nw
        have key := (pick l).mpr rfl
        have z0 : n ∈ x ↔ ColumnZero k x n := by
          refine ⟨fun h => .inr ⟨⟨j,jk⟩,h⟩,?_⟩
          rintro (⟨zk|lk,_⟩|⟨_,h⟩)
          · exact (zk j (succMem jk)).elim
          · exact (lk.2 ⟨j,jk⟩).elim
          exact h
        exact z0.trans ((seen m b n x l mb ⟨F',kf,mx⟩ nw key).1.trans
          ((key.aligned H hw num (typed gh mb).2 nw cel).1.symm.trans
            ((cel.zero nw).trans (and_iff_right nw).symm)))
      exact iff_of_false (fun h => nw (shape.2.1 j jk n h)) (fun h => nw h.1)
    have lk : lim k := ⟨zk,succ'⟩
    have gx := shape.2.2 lk
    refine .inr (.inr ⟨lk,gx,?_⟩)
    intro n r
    by_cases nw : n ∈ w
    · obtain ⟨l,_,pick⟩ := firstNumber H hw num (typed gh mb).2 nw
      have key := (pick l).mpr rfl
      exact ((seen m b n x l mb ⟨F',kf,mx⟩ nw key).2 lk r).trans
        (((key.aligned H hw num (typed gh mb).2 nw cel).2 lk r).symm.trans
          ((cel.atLimit lk).2 n r))
    exact iff_of_false (fun h => nw (typed gx h).1) (fun h => nw h.1)
  exact label

#print axioms SeenProfile.read
end IU4102.Native
