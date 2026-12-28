import IU4102JointInsensitivity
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

def OutsideRows (w I z o N k i j S : V) : Prop :=
  ∀ t, t ∈ S ↔ t ∈ w ∧ ¬ ∃ r m n, CellPosition w I z o N t r m n ∧ (r = k ∨ r = i ∨ r = j)

theorem outsideRows (H : ZF V) (w I z o N k i j : V) :
    ∃ S, OutsideRows w I z o N k i j S :=
  sep H w (fun t => ¬ ∃ r m n, CellPosition w I z o N t r m n ∧ (r = k ∨ r = i ∨ r = j))
    (.imp (ex (ex (ex (both (cellPositionF 4 5 6 7 8 3 2 1 0)
      (alt (.eq 2 9) (alt (.eq 2 10) (.eq 2 11))))))) .bot)
    (push w (push I (push z (push o (push N (push k (push i fun _ => j)))))))
    (by intro; simp only [sat,exS,andS,orS,cellPositionS,Not,push])

theorem OutsideRows.ground (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (tail' : OutsideRows w I z o N k i j S) (pos : CellPosition w I z o N t r m n) :
    t ∉ S ↔ r = k ∨ r = i ∨ r = j := by
  constructor
  · intro out
    have inside : ∃ r m n, CellPosition w I z o N t r m n ∧ (r = k ∨ r = i ∨ r = j) :=
      Classical.byContradiction fun bad => out ((tail' t).mpr ⟨(pos.extent bank).1,bad⟩)
    obtain ⟨r',_,_,pt,rank⟩ := inside
    cases (pos.fixed num bank pt).1
    exact rank
  exact fun rank mem => ((tail' t).mp mem).2 ⟨r,m,n,pos,rank⟩

theorem cutMask (H : ZF V) (c S : V) : ∃ B : V, ∀ j, j ∈ B ↔ j ∈ c ∧ j ∉ S :=
  sep H c (fun j => j ∉ S) (.imp (.mem 0 1) .bot) (fun _ => S)
    (by intro; simp only [sat,Not,push])

theorem PostCopy.front (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (tail' : OutsideRows w I z o N k i j S)
    (post : PostCopy w a L W k i j l p q D)
    (marks : MarkBank w a L W T) (per : TreeAction w a L W U)
    (raw : RawAddressData w a D) (raw' : RawAddressData w a Z)
    (payload : MarkedPayloads T U D k Z) (edges : MarkedLinks e T U d D Z)
    (ei : ∃ r, val e i r ∧ r ∈ d) (ej : j ∈ a → ∃ r, val e j r ∧ r ∈ d)
    (cw : c ∈ w) (cut : ∀ t, t ∈ B ↔ t ∈ c ∧ t ∉ S) :
    ∃ T' R Y, Grows w a L W T U T' R ∧ DiagramMove w a L W R D Y ∧
      Near w I z o N B Z Y ∧ RecordedWindow w L W I z o N T' R D c := by
  obtain ⟨b,bw,bd⟩ := slotBound H trees.nats num bank cw
  have fit := StripFit.fromMarks ki ij per raw' payload edges ei ej b
  obtain ⟨T₀,R,Y,grows,mv,ok,h₀,h₁,h₂⟩ :=
    post.completeStrip H trees zz tr zk ki ij ia bw marks per raw raw' fit
  have low := ok.readings H zk ki ij raw' mv h₀ h₁ h₂
  obtain ⟨T',bank',inc,rec'⟩ := grows.1.recordWindow H trees num bank mv cw
  refine ⟨T',R,Y,grows.chain ⟨bank',mv.per,inc,fun _ _ _ _ x => x⟩,mv,?_,rec'⟩
  intro t r x y p q tb pos xp xq
  obtain ⟨tc,ts⟩ := (cut _).mp tb
  obtain ⟨xb,yb⟩ := bd _ _ _ _ tc pos
  exact low _ _ _ _ _ (pos.extent bank).2.1 ((tail'.ground num bank pos).mp ts) xb yb xp xq

end IU4102.Native
