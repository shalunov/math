import IU4102CellPosition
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


def SectionCode (w I z o N D x : V) : Prop :=
  maps x w w ∧ ∀ j u, val x j u ↔ j ∈ w ∧ RawSupply w I z o N D j u

def sectionCodeF (w I z o N D x : Nat) : F :=
  both (mapsF x w w) (.all (.all (iffF (valF (x+2) 1 0) (both (.mem 1 (w+2))
    (rawSupplyF (w+2) (I+2) (z+2) (o+2) (N+2) (D+2) 1 0)))))

theorem sectionCodeS (s : Nat → V) (w I z o N D x : Nat) :
    sat (sectionCodeF w I z o N D x) s ↔
      SectionCode (s w) (s I) (s z) (s o) (s N) (s D) (s x) := by
  simp only [sectionCodeF,SectionCode,andS,mapsS,sat,iffS,valS,rawSupplyS,push]

theorem PhysicalChart.sectionCode (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (dx : D ∈ X) :
    ∃ x, val p x D ∧ SectionCode w I z o N D x := by
  have rd := (chart.space D).mp dx
  obtain ⟨x,gx,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (RawSupply w I z o N D) (rawSupplyF 2 3 4 5 6 7 1 0)
    (push w (push I (push z (push o (push N (fun _ => D)))))) (by intros; simp only [rawSupplyS,push])
    (fun j _ => rawSupply H hw num bank rd j)
  obtain ⟨T,xt⟩ := total chart.fn gx
  have rt := (chart.space T).mp (typed chart.fn xt).2
  have eq : D = T := by
    apply graphValUnique H rd.family rt.family
    intro i f
    by_cases ia : i ∈ a
    · suffices copy : ∀ m v, m ∈ w → rel D i m v → rel T i m v from rawByCells H rd rt ia copy f
      intro m v mw mv
      obtain ⟨b,mb⟩ := bank.slot ia mw
      apply (chart.cell bank xt mb).mpr
      obtain ⟨s,ds,sv⟩ := mv
      apply suppliedCell H hw (typed (rd.roster ds) sv).2
      intro n u nw
      obtain ⟨j,pos⟩ := bank.position H hw num ia mw nw
      refine (pos.digit H hw num bank mb x u).trans ((read j u).trans ⟨?_,
        fun v' => ⟨(pos.extent bank).1,.inl ⟨i,m,n,v,pos,⟨s,ds,sv⟩,v'⟩⟩⟩)
      rintro ⟨_,⟨i',m',n',v',pos',mv',sup⟩|⟨no,_⟩⟩
      · obtain ⟨rfl,rfl,rfl⟩ := pos.fixed num bank pos'
        exact (unique (rd.roster ds) ((rd.readCell ds).mp mv') sv) ▸ sup
      exact (no ⟨i,m,n,pos⟩).elim
    exact iff_of_false (fun t' => ia (typed rd.family t').1) (fun t' => ia (typed rt.family t').1)
  exact ⟨x,eq.symm ▸ xt,gx,read⟩

theorem PhysicalChart.onto (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) : onto p (el X) := by
  intro D dx
  obtain ⟨x,xd,_⟩ := chart.sectionCode H hw num bank dx
  exact ⟨x,xd⟩

def HeadMask (w I z o N k j : V) : Prop :=
  ∃ i m n, CellPosition w I z o N j i m n ∧ i ∈ k

def headMaskF (w I z o N k j : Nat) : F :=
  ex (ex (ex (both (cellPositionF (w+3) (I+3) (z+3) (o+3) (N+3) (j+3) 2 1 0) (.mem 2 (k+3)))))

theorem headMaskS (s : Nat → V) (w I z o N k j : Nat) :
    sat (headMaskF w I z o N k j) s ↔
      HeadMask (s w) (s I) (s z) (s o) (s N) (s k) (s j) := by
  simp only [headMaskF,HeadMask,exS,andS,cellPositionS,sat,push]

theorem headMask (H : ZF V) (w I z o N k : V) :
    ∃ S : V, ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j :=
  sep H w (HeadMask w I z o N k) (headMaskF 1 2 3 4 5 6 0)
    (push w (push I (push z (push o (push N (fun _ => k)))))) (by intro; simp only [headMaskS,push])

theorem CellPosition.head (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pos : CellPosition w I z o N j i m n) : j ∈ S ↔ i ∈ k := by
  refine (mask j).trans ⟨?_,fun ik => ⟨(pos.extent bank).1,i,m,n,pos,ik⟩⟩
  rintro ⟨_,i',m',n',pos',ik⟩
  exact (pos'.fixed num bank pos).1 ▸ ik


end IU4102.Native
