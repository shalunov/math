import IU4102SlotData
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

def SupplyDigit (k v n u : V) : Prop :=
  ((void k ∨ lim k) ∧ val v n u) ∨
  ((∃ j, succ j k) ∧ ((n ∈ v ∧ void u) ∨ (n ∉ v ∧ ∃ b, void b ∧ succ b u)))

def supplyDigitF (k v n u : Nat) : F :=
  alt (both (alt (voidF k) (limF k)) (valF v n u))
    (both (ex (succF 0 (k+1))) (alt (both (.mem n v) (voidF u))
      (both (.imp (.mem n v) .bot) (ex (both (voidF 0) (succF 0 (u+1)))))))

theorem supplyDigitS (s : Nat → V) (k v n u : Nat) :
    sat (supplyDigitF k v n u) s ↔
      SupplyDigit (s k) (s v) (s n) (s u) := by
  simp only [supplyDigitF,SupplyDigit,orS,andS,voidS,limS,valS,exS,succS,sat,Not,push]

theorem supplyDigit (H : ZF V) (hw : omega w) (cell : CellShape w k v) (nw : n ∈ w) :
    ∃ u, u ∈ w ∧ ∀ r, SupplyDigit k v n r ↔ r = u := by
  by_cases sk : ∃ j, succ j k
  · have iff' (r : V) : SupplyDigit k v n r ↔
        (n ∈ v ∧ void r) ∨ (n ∉ v ∧ ∃ b, void b ∧ succ b r) := by
      refine ⟨fun h' => (h'.resolve_left ?_).2,fun h' => .inr ⟨sk,h'⟩⟩
      rintro ⟨zk|lk,_⟩
      · obtain ⟨j,jk⟩ := sk
        exact zk j (succMem jk)
      exact lk.2 sk
    obtain ⟨b,bw,zb⟩ := hw.1.1
    by_cases nv : n ∈ v
    · exact ⟨b,bw,fun r => (iff' r).trans ⟨fun h' =>
        emptyEq H (h'.resolve_right fun e' => e'.1 nv).2 zb,fun e' => .inl ⟨nv,e'.symm ▸ zb⟩⟩⟩
    obtain ⟨c,cw,bc⟩ := hw.1.2 b bw
    refine ⟨c,cw,fun r => (iff' r).trans
      ⟨?_,fun e' => .inr ⟨nv,b,zb,e'.symm ▸ bc⟩⟩⟩
    intro h'
    obtain ⟨_,d,zd,dv⟩ := h'.resolve_left fun e' => nv e'.1
    exact succEq H ((emptyEq H zd zb) ▸ dv) bc
  have test : void k ∨ lim k := by
    by_cases zk : void k
    · exact .inl zk
    exact .inr ⟨zk,sk⟩
  have gv : maps v w w := by
    rcases test with zk|lk
    · exact retype (cell.1 zk) fun _ _ t' => bitsInsideOmega H hw (typed (cell.1 zk) t').2
    exact cell.2.2 lk
  obtain ⟨u,nu⟩ := total gv nw
  exact ⟨u,(typed gv nu).2,fun r => ⟨fun h' =>
    unique gv (h'.resolve_right fun e' => sk e'.1).2 nu,fun e' => .inl ⟨test,e'.symm ▸ nu⟩⟩⟩

theorem suppliedCell (H : ZF V) (hw : omega w)
    (cell : CellShape w k v)
    (supplied : ∀ n u, n ∈ w → (TrialDigit w I z o x m n u ↔ SupplyDigit k v n u)) :
    TrialCell w I z o x k m v := by
  have read (reg : void k ∨ lim k) (n u : V) (nw : n ∈ w) :
      TrialDigit w I z o x m n u ↔ val v n u := by
    refine (supplied n u nw).trans ⟨fun h' => (h'.resolve_right ?_).2,
      fun nv => .inl ⟨reg,nv⟩⟩
    rintro ⟨⟨j,jk⟩,_⟩
    exact reg.elim (fun zk => zk j (succMem jk)) (fun lk => lk.2 ⟨j,jk⟩)
  by_cases sk : ∃ j, succ j k
  · obtain ⟨j,jk⟩ := sk
    refine .inr (.inl ⟨⟨j,jk⟩,fun n => ⟨fun nv => ?_,?_⟩⟩)
    · have nw := cell.2.1 j jk n nv
      obtain ⟨b,_,zb⟩ := hw.1.1
      exact ⟨nw,b,(supplied n b nw).mpr (.inr ⟨⟨j,jk⟩,.inl ⟨nv,zb⟩⟩),zb⟩
    rintro ⟨nw,u,du,zu⟩
    rcases (supplied n u nw).mp du with ⟨zk|lk,_⟩|⟨_,⟨nv,_⟩|⟨_,b,_,bu⟩⟩
    · exact (zk j (succMem jk)).elim
    · exact (lk.2 ⟨j,jk⟩).elim
    · exact nv
    · exact (zu b (succMem bu)).elim
  by_cases zk : void k
  · have gv := cell.1 zk
    refine .inl ⟨zk,retype gv (fun _ _ _ => trivial),fun n u => ⟨fun nu => ?_,?_⟩⟩
    · obtain ⟨nw,bit⟩ := typed gv nu
      refine ⟨nw,?_⟩
      rcases bit with zu|⟨b,zb,bu⟩
      · exact .inl ⟨⟨u,(read (.inl zk) n u nw).mpr nu,zu⟩,zu⟩
      refine .inr ⟨?_,b,zb,bu⟩
      rintro ⟨r,dr,zr⟩
      exact zr b ((unique gv nu ((read (.inl zk) n r nw).mp dr)) ▸ succMem bu)
    rintro ⟨nw,⟨⟨r,dr,zr⟩,zu⟩|⟨nt,b,zb,bu⟩⟩
    · exact (emptyEq H zr zu) ▸ (read (.inl zk) n r nw).mp dr
    obtain ⟨r,nr⟩ := total gv nw
    rcases (typed gv nr).2 with zr|⟨d,zd,dr⟩
    · exact (nt ⟨r,(read (.inl zk) n r nw).mpr nr,zr⟩).elim
    exact (succEq H ((emptyEq H zd zb) ▸ dr) bu) ▸ nr
  have lk : lim k := ⟨zk,sk⟩
  have gv := cell.2.2 lk
  exact .inr (.inr ⟨lk,gv,fun n u => ⟨fun nu =>
    ⟨(typed gv nu).1,(read (.inr lk) n u (typed gv nu).1).mpr nu⟩,
    fun h' => (read (.inr lk) n u h'.1).mp h'.2⟩⟩)


end IU4102.Native
