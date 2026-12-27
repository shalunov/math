import IU4102ColumnRead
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

theorem trialReal (H : ZF V) (hw : omega w) (I z o x m : V) :
    ∃ f, graph f (el w) Bits ∧ ∀ g, TrialReal w I z o x m g ↔ g = f := by
  obtain ⟨b,bw,zb⟩ := hw.1.1
  obtain ⟨c,_,bc⟩ := hw.1.2 b bw
  obtain ⟨f,gf,read⟩ := codedGraph (A := el w) (T := Bits) H ⟨w,fun _ => Iff.rfl⟩
    (TrialBit w I z o x m) (trialBitF 2 3 4 5 6 7 1 0)
    (push w (push I (push z (push o (push x (fun _ => m)))))) (by intros; simp only [trialBitS,push])
    (by
      intro n _
      by_cases test : ZeroTrial w I z o x m n
      · exact ⟨b,.inl zb,fun v => ⟨fun h' =>
          emptyEq H (h'.resolve_right fun e' => e'.1 test).2 zb,fun e' => .inl ⟨test,e'.symm ▸ zb⟩⟩⟩
      refine ⟨c,.inr ⟨b,zb,bc⟩,fun v =>
        ⟨?_,fun e' => .inr ⟨test,b,zb,e'.symm ▸ bc⟩⟩⟩
      intro h'
      obtain ⟨_,d,zd,dv⟩ := h'.resolve_left fun e' => test e'.1
      exact succEq H ((emptyEq H zd zb) ▸ dv) bc)
  have test : TrialReal w I z o x m f := ⟨retype gf fun _ _ _ => trivial,read⟩
  exact ⟨f,gf,fun g => ⟨fun h' => graphValUnique H h'.1 gf fun n v =>
    (h'.2 n v).trans (read n v).symm,fun e' => e'.symm ▸ test⟩⟩

theorem trialCell (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (gx : maps x w w) (k : V) (mw : m ∈ w) :
    ∃ f, CellShape w k f ∧ ∀ g, TrialCell w I z o x k m g ↔ g = f := by
  by_cases zk : void k
  · obtain ⟨f,gf,ef⟩ := trialReal H hw I z o x m
    refine ⟨f,⟨fun _ => gf,fun j jk => (zk j (succMem jk)).elim,fun lk => (lk.1 zk).elim⟩,
      fun g => ⟨?_,fun e' => .inl ⟨zk,(ef g).mpr e'⟩⟩⟩
    rintro (⟨_,h'⟩|⟨⟨j,jk⟩,_⟩|⟨lk,_⟩)
    · exact (ef g).mp h'
    · exact (zk j (succMem jk)).elim
    · exact (lk.1 zk).elim
  by_cases sk : ∃ j, succ j k
  · obtain ⟨f,gf,ef⟩ := trialMask H w I z o x m
    refine ⟨f,⟨fun e' => (zk e').elim,fun _ _ => gf,fun lk => (lk.2 sk).elim⟩,
      fun g => ⟨?_,fun e' => .inr (.inl ⟨sk,(ef g).mpr e'⟩)⟩⟩
    rintro (⟨e',_⟩|⟨_,h'⟩|⟨lk,_⟩)
    · exact (zk e').elim
    · exact (ef g).mp h'
    · exact (lk.2 sk).elim
  obtain ⟨f,gf,ef⟩ := trialStream H hw num gx mw
  refine ⟨f,⟨fun e' => (zk e').elim,fun j jk => (sk ⟨j,jk⟩).elim,fun _ => gf⟩,
    fun g => ⟨?_,fun e' => .inr (.inr ⟨⟨zk,sk⟩,(ef g).mpr e'⟩)⟩⟩
  rintro (⟨e',_⟩|⟨e',_⟩|⟨_,h'⟩)
  · exact (zk e').elim
  · exact (sk e').elim
  · exact (ef g).mp h'

def ColumnZero (k f n : V) : Prop :=
  ((void k ∨ lim k) ∧ ∃ v, val f n v ∧ void v) ∨ ((∃ j, succ j k) ∧ n ∈ f)

theorem TrialCell.zero (cell : TrialCell w I z o x k m f) (nw : n ∈ w) :
    ColumnZero k f n ↔ ZeroTrial w I z o x m n := by
  rcases cell with ⟨zk,_,bit⟩|⟨sk,mask⟩|⟨lk,_,stream⟩
  · constructor
    · rintro (⟨_,b,nb,zb⟩|⟨⟨j,jk⟩,_⟩)
      · rcases ((bit n b).mp nb).2 with ⟨ok,_⟩|⟨_,c,_,cb⟩
        · exact ok
        · exact (zb c (succMem cb)).elim
      exact (zk j (succMem jk)).elim
    · rintro ⟨v,vn,zv⟩
      exact .inl ⟨.inl zk,v,(bit n v).mpr ⟨nw,.inl ⟨⟨v,vn,zv⟩,zv⟩⟩,zv⟩
  · refine ⟨?_,fun t' => .inr ⟨sk,(mask n).mpr ⟨nw,t'⟩⟩⟩
    rintro (⟨zk|lk,_⟩|⟨_,nf⟩)
    · obtain ⟨j,jk⟩ := sk
      exact (zk j (succMem jk)).elim
    · exact (lk.2 sk).elim
    · exact ((mask n).mp nf).2
  · refine ⟨?_,fun ⟨v,vn,zv⟩ => .inl ⟨.inr lk,v,(stream n v).mpr ⟨nw,vn⟩,zv⟩⟩
    rintro (⟨_,v,nv,zv⟩|⟨sk,_⟩)
    · exact ⟨v,((stream n v).mp nv).2,zv⟩
    · exact (lk.2 sk).elim

theorem FreeColumns.noCollision (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (gx : maps x w w) (cols : FreeColumns w I z o x) (mw : m ∈ w) (lw : l ∈ w)
    (fm : TrialCell w I z o x k m f) (gl : TrialCell w I z o x k l g) :
    f = g ↔ m = l := by
  constructor
  · rintro rfl
    apply Classical.byContradiction
    intro ne
    obtain ⟨n,u,v,nw,tu,tv,zu,nv⟩ := cols m l mw lw ne
    obtain ⟨b,tb,zb⟩ := (gl.zero nw).mp ((fm.zero nw).mpr ⟨u,tu,zu⟩)
    exact nv ((trialSingle H hw num gx lw nw tb tv) ▸ zb)
  · rintro rfl
    obtain ⟨_,_,eq⟩ := trialCell H hw num gx k mw
    exact ((eq f).mp fm).trans ((eq g).mp gl).symm


end IU4102.Native
