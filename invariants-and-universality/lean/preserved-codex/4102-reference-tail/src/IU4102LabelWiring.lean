import IU4102CoordinateProjection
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


def LabelWire (w I z o N k h i j : V) : Prop :=
  ∃ m n b, CellPosition w I z o N i k m n ∧ val h m b ∧ FirstNumber w I z o b n j

def labelWireF (w I z o N k h i j : Nat) : F :=
  ex (ex (ex (both (cellPositionF (w+3) (I+3) (z+3) (o+3) (N+3) (i+3) (k+3) 2 1)
    (both (valF (h+3) 2 0) (firstNumberF (w+3) (I+3) (z+3) (o+3) 0 1 (j+3))))))

theorem labelWireS (s : Nat → V) (w I z o N k h i j : Nat) :
    sat (labelWireF w I z o N k h i j) s ↔
      LabelWire (s w) (s I) (s z) (s o) (s N) (s k) (s h) (s i) (s j) := by
  simp only [labelWireF,LabelWire,exS,andS,cellPositionS,valS,firstNumberS,push]

theorem LabelWire.single (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (gh : maps h w w) (l : LabelWire w I z o N k h i j) (r' : LabelWire w I z o N k h i d) :
    j = d := by
  obtain ⟨m,n,b,pos,mb,jb⟩ := l
  obtain ⟨m',n',b',pos',mb',db⟩ := r'
  obtain ⟨_,rfl,rfl⟩ := pos.fixed num bank pos'
  obtain ⟨r,_,read⟩ := firstNumber H hw num (typed gh mb).2 pos.1
  exact ((read j).mp jb).trans ((read d).mp ((unique gh mb' mb) ▸ db)).symm

theorem LabelWire.inject (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ih : inj h) (l : LabelWire w I z o N k h i j) (r' : LabelWire w I z o N k h d j) : i = d := by
  obtain ⟨m,n,b,⟨nw,c,mc,ic⟩,mb,jb⟩ := l
  obtain ⟨m',n',b',⟨_,c',mc',dc⟩,mb',jb'⟩ := r'
  obtain ⟨rfl,rfl⟩ := num.unique j b n b' n' jb.2.1 jb'.2.1
  have eq := ih m m' b mb mb'
  subst m'
  obtain ⟨r,_,read⟩ := firstNumber H hw num (bank.typeOf mc).2.2 nw
  exact ((read i).mp ic).trans ((read d).mp ((bank.single mc' mc) ▸ dc)).symm

def RouteSlot (w I z o N k h f g i b : V) : Prop :=
  (∃ j, LabelWire w I z o N k h i j ∧ val f j b) ∨
    ((¬ ∃ j, LabelWire w I z o N k h i j) ∧ val g i b)

def routeSlotF (w I z o N k h f g i b : Nat) : F :=
  alt (ex (both (labelWireF (w+1) (I+1) (z+1) (o+1) (N+1) (k+1) (h+1) (i+1) 0)
      (valF (f+1) 0 (b+1))))
    (both (.imp (ex (labelWireF (w+1) (I+1) (z+1) (o+1) (N+1) (k+1) (h+1) (i+1) 0)) .bot)
      (valF g i b))

theorem routeSlotS (s : Nat → V) (w I z o N k h f g i b : Nat) :
    sat (routeSlotF w I z o N k h f g i b) s ↔
      RouteSlot (s w) (s I) (s z) (s o) (s N) (s k) (s h) (s f) (s g) (s i) (s b) := by
  simp only [routeSlotF,RouteSlot,orS,exS,andS,labelWireS,valS,Not,sat,push]

theorem wireSlots (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (gh : maps h w w) (ih : inj h) (col : ThreeInjections w f g r) (k : V) :
    ∃ q, maps q w w ∧ inj q ∧
      ∀ i j b, LabelWire w I z o N k h i j → val f j b → val q i b := by
  obtain ⟨q,gq,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (RouteSlot w I z o N k h f g) (routeSlotF 2 3 4 5 6 7 8 9 10 1 0)
    (push w (push I (push z (push o (push N (push k (push h (push f (fun _ => g))))))))) (by intros; simp only [routeSlotS,push]) (by
      intro i iw
      by_cases ran : ∃ j, LabelWire w I z o N k h i j
      · obtain ⟨j,wire⟩ := ran
        have jw : j ∈ w := by
          obtain ⟨_,_,_,_,_,key⟩ := wire
          exact key.1
        obtain ⟨b,jb⟩ := total col.first jw
        refine ⟨b,(typed col.first jb).2,fun v => ⟨?_,fun eq => .inl ⟨j,wire,eq.symm ▸ jb⟩⟩⟩
        rintro (⟨l,s',lv⟩|⟨no,_⟩)
        · exact unique col.first ((s'.single H hw num bank gh wire) ▸ lv) jb
        exact (no ⟨j,wire⟩).elim
      obtain ⟨b,ib⟩ := total col.second iw
      exact ⟨b,(typed col.second ib).2,fun v => ⟨fun h' => unique col.second
        (h'.resolve_left fun ⟨j,wire,_⟩ => ran ⟨j,wire⟩).2 ib,fun eq => .inr ⟨ran,eq.symm ▸ ib⟩⟩⟩)
  refine ⟨q,gq,?_,?_⟩
  · intro i j b ib jb
    rcases ((read i b).mp ib).2 with ⟨m,l,mb⟩|⟨_,ib'⟩ <;>
      rcases ((read j b).mp jb).2 with ⟨n,r',nb⟩|⟨_,jb'⟩
    · exact l.inject H hw num bank ih ((col.i₀ n m b nb mb) ▸ r')
    · exact (col.sep₀₁ m j b mb jb').elim
    · exact (col.sep₀₁ n i b nb ib').elim
    exact col.i₁ i j b ib' jb'
  intro i j b wire jb
  apply (read i b).mpr
  refine ⟨?_,.inl ⟨j,wire,jb⟩⟩
  obtain ⟨_,_,_,pos,_⟩ := wire
  exact (pos.extent bank).1

end IU4102.Native
