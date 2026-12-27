import IU4102BoundedComparison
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


def ReverseBound (w f k : V) : Prop :=
  ∃ d, d ∈ w ∧ ∀ i j, val f i j → j ∈ k → i ∈ d

def reverseBoundF (w f k : Nat) : F :=
  ex (both (.mem 0 (w+1))
    (.all (.all (.imp (valF (f+3) 1 0) (.imp (.mem 0 (k+3)) (.mem 1 2))))))

theorem reverseBoundS (s : Nat → V) (w f k : Nat) :
    sat (reverseBoundF w f k) s ↔
      ReverseBound (s w) (s f) (s k) := by
  simp only [reverseBoundF,ReverseBound,exS,andS,sat,valS,push]

theorem reverseBound (H : ZF V) (hw : omega w) (gf : maps f w w) (inj' : inj f) (kw : k ∈ w) :
    ReverseBound w f k := by
  refine stepInduction H hw (ReverseBound w f) (reverseBoundF 1 2 0)
    (push w fun _ => f) (by intro; simp only [reverseBoundS,push]) ?_ ?_ k kw
  · exact fun i iw zi => ⟨i,iw,fun _ j _ ji => (zi j ji).elim⟩
  rintro i j _ _ ij ⟨d,dw,bd⟩
  by_cases ran : ∃ t, val f t i
  · obtain ⟨t,ti⟩ := ran
    obtain ⟨s,sw,ts⟩ := hw.1.2 t (typed gf ti).1
    obtain ⟨l,lw,dl,sl⟩ := jointLength H hw dw sw
    refine ⟨l,lw,?_⟩
    intro b c bc cj
    rcases (ij c).mp cj with ci|rfl
    · exact dl b (bd b c bc ci)
    exact (inj' t b c ti bc) ▸ sl t (succMem ts)
  refine ⟨d,dw,?_⟩
  intro b c bc cj
  rcases (ij c).mp cj with ci|rfl
  · exact bd b c bc ci
  exact (ran ⟨b,bc⟩).elim

def RestoreValue (f x y j d : V) : Prop :=
  (∃ i, val f i j ∧ val y i d) ∨ ((¬ ∃ i, val f i j) ∧ val x j d)

def restoreValueF (f x y j d : Nat) : F :=
  alt (ex (both (valF (f+1) 0 (j+1)) (valF (y+1) 0 (d+1))))
    (both (.imp (ex (valF (f+1) 0 (j+1))) .bot) (valF x j d))

theorem restoreValueS (s : Nat → V) (f x y j d : Nat) :
    sat (restoreValueF f x y j d) s ↔
      RestoreValue (s f) (s x) (s y) (s j) (s d) := by
  simp only [restoreValueF,RestoreValue,orS,exS,andS,valS,Not,sat,push]

theorem restoreValue (H : ZF V) (gf : maps f w w) (inj' : inj f) (gx : maps x w w) (gy : maps y w w) :
    ∃ s, maps s w w ∧ ∀ j d, val s j d ↔ j ∈ w ∧ RestoreValue f x y j d := by
  exact codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (RestoreValue f x y) (restoreValueF 2 3 4 1 0) (push f (push x fun _ => y))
    (by intros; simp only [restoreValueS,push]) (by
      intro j jw
      by_cases ran : ∃ i, val f i j
      · obtain ⟨i,ij⟩ := ran
        obtain ⟨v,iv⟩ := total gy (typed gf ij).1
        refine ⟨v,(typed gy iv).2,fun d => ⟨?_,fun eq => .inl ⟨i,ij,eq.symm ▸ iv⟩⟩⟩
        rintro (⟨b,bj,bd⟩|⟨no,_⟩)
        · exact unique gy ((inj' b i j bj ij) ▸ bd) iv
        exact (no ⟨i,ij⟩).elim
      obtain ⟨v,jv⟩ := total gx jw
      exact ⟨v,(typed gx jv).2,fun d => ⟨fun h' => unique gx
        (h'.resolve_left fun ⟨i,ij,_⟩ => ran ⟨i,ij⟩).2 jv,fun eq => .inr ⟨ran,eq.symm ▸ jv⟩⟩⟩)

def ReadCoordinates (w f x y : V) : Prop :=
  maps y w w ∧ ∀ i j, val f i j → ∀ d, val y i d ↔ val x j d

def readCoordinatesF (w f x y : Nat) : F :=
  both (mapsF y w w) (.all (.all (.imp (valF (f+2) 1 0)
    (.all (iffF (valF (y+3) 2 0) (valF (x+3) 1 0))))))

theorem readCoordinatesS (s : Nat → V) (w f x y : Nat) :
    sat (readCoordinatesF w f x y) s ↔
      ReadCoordinates (s w) (s f) (s x) (s y) := by
  simp only [readCoordinatesF,ReadCoordinates,andS,mapsS,sat,valS,iffS,push]

theorem coordinateProjection (H : ZF V) (hw : omega w) (gf : maps f w w) (inj' : inj f) :
    ∃ p, OpenParam w p ∧ ∀ x y, val p x y ↔ maps x w w ∧ ReadCoordinates w f x y := by
  obtain ⟨p,gp,read⟩ := codedGraph (A := RealStream w) (T := RealStream w) H (graphSpace H w w)
    (ReadCoordinates w f) (readCoordinatesF 2 3 1 0) (push w fun _ => f)
    (by intros; simp only [readCoordinatesS,push]) (by
      intro x gx
      obtain ⟨y,gy,ry⟩ := chain H gf gx
      have ok : ReadCoordinates w f x y := by
        refine ⟨gy,?_⟩
        intro i j ij d
        rw [ry]
        exact ⟨fun ⟨l,il,ld⟩ => (unique gf il ij) ▸ ld,fun jd => ⟨j,ij,jd⟩⟩
      refine ⟨y,gy,fun t => ⟨?_,fun eq => eq.symm ▸ ok⟩⟩
      intro h'
      apply graphValUnique H h'.1 gy
      intro i d
      by_cases iw : i ∈ w
      · obtain ⟨j,ij⟩ := total gf iw
        exact (h'.2 i j ij d).trans (ok.2 i j ij d).symm
      exact iff_of_false (fun id' => iw (typed h'.1 id').1) (fun id' => iw (typed gy id').1))
  refine ⟨p,⟨gp,?_,?_⟩,read⟩
  · intro x y k xy kw
    apply controlByDigits H hw _ kw
    intro i iw
    obtain ⟨j,ij⟩ := total gf iw
    obtain ⟨d,dw,jd⟩ := hw.1.2 j (typed gf ij).2
    exact ⟨d,dw,fun s t st eq v => (((read x y).mp xy).2.2 i j ij v).trans
      ((eq j v (succMem jd)).trans (((read s t).mp st).2.2 i j ij v).symm)⟩
  intro x y k xy kw
  obtain ⟨d,dw,bd⟩ := reverseBound H hw gf inj' kw
  refine ⟨d,dw,?_⟩
  intro v gv eq
  obtain ⟨s,gs,rs⟩ := restoreValue H gf inj' (typed gp xy).1 gv
  have hit (i j : V) (ij : val f i j) (t : V) : val v i t ↔ val s j t := by
    refine ⟨fun it => (rs j t).mpr ⟨(typed gf ij).2,.inl ⟨i,ij,it⟩⟩,?_⟩
    intro jt
    rcases ((rs j t).mp jt).2 with ⟨b,bj,bt⟩|⟨bad,_⟩
    · exact (inj' b i j bj ij) ▸ bt
    exact (bad ⟨i,ij⟩).elim
  refine ⟨s,(read s v).mpr ⟨gs,gv,hit⟩,?_⟩
  intro j b jk
  by_cases ran : ∃ i, val f i j
  · obtain ⟨i,ij⟩ := ran
    exact (((read x y).mp xy).2.2 i j ij b).symm.trans ((eq i b (bd i j ij jk)).trans (hit i j ij b))
  exact ⟨fun jb => (rs j b).mpr ⟨(typed (typed gp xy).1 jb).1,.inr ⟨ran,jb⟩⟩,
    fun jb => (((rs j b).mp jb).2.resolve_left fun ⟨i,ij,_⟩ => ran ⟨i,ij⟩).2⟩

end IU4102.Native
