import IU4102LockDemandRow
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



theorem StreamProduct.stripRoster (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i) (ia : i ∈ a) (zk : void k) (prod : StreamProduct w u v) (ad : AD w)
    (op : OpenParam w g) (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ q, Passes w A q →
      ∀ b h₀ h₁, b ∈ w → FitStrip w a L W k b h₀ → FitStrip w a L W k b h₁ →
      ∀ n, n ∈ w → StripPass w I z o N k u v g D b h₀ h₁ n q := by
  obtain ⟨J,gJ,ij⟩ := historyIndex H trees.nats ad
  obtain ⟨R,rs⟩ := graphSpace H w w
  obtain ⟨A,ga,read⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (StripRow w a L W I z o N J k u v g D) (stripRowF 2 3 4 5 6 7 8 9 10 11 12 13 14 15 1 0)
    (push w (push a (push L (push W (push I (push z (push o (push N (push J (push k (push u (push v (push g (fun _ => D))))))))))))))
    (by intros; simp only [stripRowS,push])
    (by
      intro l lw
      obtain ⟨T,rt⟩ := sep H R (DemandStrip w a L W I z o N J k u v g D l)
        (demandStripF 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 0)
        (push w (push a (push L (push W (push I (push z (push o (push N (push J (push k (push u (push v (push g (push D (fun _ => l)))))))))))))))
        (by intro; simp only [demandStripS,push])
      have rd : StripRow w a L W I z o N J k u v g D l T := fun x => (rt x).trans (and_congr (rs x) Iff.rfl)
      exact ⟨T,rd.openDense H trees num bank ki ia zk prod ij op tests lw,fun U => ⟨fun h' =>
        ext H fun x => (h' x).trans (rd x).symm,fun eq => eq.symm ▸ rd⟩⟩)
  refine ⟨A,ga,?_⟩
  intro q pq b h₀ h₁ bw fit₀ fit₁ n nw
  obtain ⟨l,lw,code⟩ := num.request gJ nw bw bw fit₀.1 fit₁.1
  obtain ⟨T,lt,qt⟩ := pq l lw
  exact ((((read _ _).mp lt).2 q).mp qt).2 _ _ _ _ ⟨code,nw,bw,fit₀,fit₁⟩

theorem StreamProduct.passStrip (prod : StreamProduct w u v)
    (axes : ∀ q r, val g q r ↔ PairAxes u v q r)
    (qp : val u q p) (qs : val v q s) (px : val u p x) (py : val v p y)
    (sl : val u s l) (sm : val v s m) (hit : StripPass w I z o N k u v g D b h₀ h₁ n q) :
    ∃ t r₀ r₁, val u t r₀ ∧ val v t r₁ ∧
      CopyStrip w I z o N k b h₀ x l r₀ ∧ CopyStrip w I z o N k b h₁ y m r₁ ∧ row D n t := by
  obtain ⟨r,t,qr,⟨j,d,r₀,r₁,rj,rd,tr₀,tr₁,
    ⟨x',l',jx,jl,left⟩,y',m',dy,dm,right'⟩,row'⟩ := hit
  obtain ⟨p',s',j',d',x₀,y₀,l₀,m₀,qp',qs',rj',rd',px',py',sl',sm',jx',jl',dy',dm'⟩ :=
    ((axes _ _).mp qr).rows
  cases unique prod.fst qp qp'
  cases unique prod.snd qs qs'
  cases unique prod.fst rj rj'
  cases unique prod.snd rd rd'
  cases unique prod.fst px px'
  cases unique prod.snd py py'
  cases unique prod.fst sl sl'
  cases unique prod.snd sm sm'
  cases unique prod.fst jx' jx
  cases unique prod.snd jl' jl
  cases unique prod.fst dy' dy
  cases unique prod.snd dm' dm
  exact ⟨t,r₀,r₁,tr₀,tr₁,left,right',row'⟩


end IU4102.Native
