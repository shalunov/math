import IU4102DigitProfile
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


theorem PhysicalChart.same (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (xd : val p x D) (yt : val p y T) (h' : ∀ j, j ∈ w → DigitProfile w I z o N x y j) : D = T := by
  have rd := (chart.space D).mp (typed chart.fn xd).2
  have rt := (chart.space T).mp (typed chart.fn yt).2
  apply graphValUnique H rd.family rt.family
  intro i f
  by_cases ia : i ∈ a
  · suffices copy : ∀ m v, m ∈ w → rel D i m v → rel T i m v from rawByCells H rd rt ia copy f
    intro m v mw mv
    obtain ⟨b,mb⟩ := bank.slot ia mw
    have cell := (chart.cell bank xd mb).mp mv
    apply (chart.cell bank yt mb).mpr
    have zero (n : V) (nw : n ∈ w) : ZeroTrial w I z o x b n ↔ ZeroTrial w I z o y b n := by
      obtain ⟨j,pos⟩ := bank.position H hw num ia mw nw
      have read (s : V) : ZeroTrial w I z o s b n ↔ VacantDigit s j :=
        ⟨fun ⟨u,du,zu⟩ => ⟨u,(pos.digit H hw num bank mb s u).mp du,zu⟩,
          fun ⟨u,ju,zu⟩ => ⟨u,(pos.digit H hw num bank mb s u).mpr ju,zu⟩⟩
      exact (read x).trans ((h' j (pos.extent bank).1 i m n pos).1.trans (read y).symm)
    rcases cell with ⟨zi,gv,test⟩|⟨si,test⟩|⟨li,gv,test⟩
    · refine .inl ⟨zi,gv,fun n t => (test n t).trans ?_⟩
      by_cases nw : n ∈ w
      · unfold TrialBit
        rw [zero n nw]
      exact iff_of_false (fun e' => nw e'.1) (fun e' => nw e'.1)
    · refine .inr (.inl ⟨si,fun n => (test n).trans ?_⟩)
      by_cases nw : n ∈ w
      · rw [zero n nw]
      exact iff_of_false (fun e' => nw e'.1) (fun e' => nw e'.1)
    refine .inr (.inr ⟨li,gv,fun n t => (test n t).trans ?_⟩)
    by_cases nw : n ∈ w
    · obtain ⟨j,pos⟩ := bank.position H hw num ia mw nw
      exact and_congr Iff.rfl ((pos.digit H hw num bank mb x t).trans
        (((h' j (pos.extent bank).1 i m n pos).2 li t).trans
          (pos.digit H hw num bank mb y t).symm))
    exact iff_of_false (fun e' => nw e'.1) (fun e' => nw e'.1)
  exact iff_of_false (fun t' => ia (typed rd.family t').1) (fun t' => ia (typed rt.family t').1)

def Near (w I z o N k D T : V) : Prop :=
  ∀ j i m n r s, j ∈ k → CellPosition w I z o N j i m n → rel D i m r → rel T i m s →
    (ColumnZero i r n ↔ ColumnZero i s n) ∧ (lim i → ∀ d, val r n d ↔ val s n d)

theorem PhysicalChart.near (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (xd : val p x D) (yt : val p y T) (k : V) :
    Near w I z o N k D T ↔ ∀ j, j ∈ k → DigitProfile w I z o N x y j := by
  constructor
  · intro near j jk i m n pos
    obtain ⟨_,ia,mw,_⟩ := pos.extent bank
    obtain ⟨b,mb⟩ := bank.slot ia mw
    obtain ⟨r,mr⟩ := ((chart.space D).mp (typed chart.fn xd).2).cellAt ia mw
    obtain ⟨s,ms⟩ := ((chart.space T).mp (typed chart.fn yt).2).cellAt ia mw
    have l := (chart.cell bank xd mb).mp mr
    have r' := (chart.cell bank yt mb).mp ms
    have eq := near j i m n r s jk pos mr ms
    exact ⟨(pos.vacant H hw num bank mb l).trans (eq.1.trans (pos.vacant H hw num bank mb r').symm),
      fun li t => (pos.pathDigit H hw num bank mb l li t).symm.trans
        ((eq.2 li t).trans (pos.pathDigit H hw num bank mb r' li t))⟩
  intro prof j i m n r s jk pos mr ms
  obtain ⟨_,ia,mw,_⟩ := pos.extent bank
  obtain ⟨b,mb⟩ := bank.slot ia mw
  have l := (chart.cell bank xd mb).mp mr
  have r' := (chart.cell bank yt mb).mp ms
  have eq := prof j jk i m n pos
  exact ⟨(pos.vacant H hw num bank mb l).symm.trans (eq.1.trans (pos.vacant H hw num bank mb r')),
    fun li t => (pos.pathDigit H hw num bank mb l li t).trans
      ((eq.2 li t).trans (pos.pathDigit H hw num bank mb r' li t).symm)⟩

theorem PhysicalChart.openCylinder (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (xd : val p x D) (tx : T ∈ X) (k : V) :
    Near w I z o N k D T ↔ ∃ y, val p y T ∧ SameWord x y k := by
  constructor
  · intro near
    obtain ⟨y,yt⟩ := chart.onto H hw num bank T tx
    have prof := (chart.near H hw num bank xd yt k).mp near
    obtain ⟨s,gs,eq⟩ := fixedHead H (typed chart.fn xd).1 k (typed chart.fn yt).1
    have join := (eq s).mpr rfl
    obtain ⟨U,su⟩ := total chart.fn gs
    have same : U = T := by
      apply chart.same H hw num bank su yt
      intro j _
      by_cases jk : j ∈ k
      · exact (digitProfileOfVal (fun d => (join.head j d jk).symm)).trans (prof j jk)
      exact digitProfileOfVal (join.tail jk)
    exact ⟨s,same ▸ su,join.head⟩
  rintro ⟨y,yt,word⟩
  exact (chart.near H hw num bank xd yt k).mpr fun j jk => digitProfileOfVal (fun d => word j d jk)


end IU4102.Native
