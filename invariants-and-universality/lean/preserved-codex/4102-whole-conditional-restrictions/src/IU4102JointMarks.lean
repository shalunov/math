import IU4102JointStitch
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

/- The requested length is enlarged after inspecting the actual open
component. The old marked payloads and links hold at every larger length. -/
set_option maxHeartbeats 1100000 in
theorem MarkedRefinement.project (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (tail' : OutsideRows w I z o N k i j S) (left : PostCopy w a L W k i j l p₂ e₂ D₀) (right' : PostCopy w a L W k i j l p₃ e₃ D₁)
    (m₀ : MarkBank w a L W S₀) (m₁ : MarkBank w a L W S₁)
    (ref' : MarkedRefinement w a L W I z o N e k p₄ p₅ M t f D₀ D₁ S₀ S₁ U₀ U₁ s d) (gp : RealTests w P) (strong : ∀ x, Passes w M x → Passes w P x)
    (nw : n ∈ w) :
    ∃ T₀ T₁ U₂ U₃ Y₂ Y₃ q r c B,
      Grows w a L W S₀ U₀ T₀ U₂ ∧ Grows w a L W S₁ U₁ T₁ U₃ ∧
      PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ T₀ T₁ U₂ U₃ Y₂ Y₃ q c ∧
      maps q w w ∧ maps r w w ∧ sub d c ∧ Served w P n r c ∧
      Locks u v B r q ∧ ∀ j, j ∈ B ↔ j ∈ c ∧ j ∉ S := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨b,bw,ei,ej⟩ := bank.incidenceDepth H hw ia j
  obtain ⟨_,_,r,c',Z₀,Z₁,mv₀,mv₁,gr,_,dc,_,pass,old,rz,rt,_,_,_,
    pay₀,pay₁,links₀,links₁,_⟩ := ref' n b nw bw
  obtain ⟨c,more,hit⟩ := gp.serve H hw (strong r pass) old.1 nw
  obtain ⟨B,cut⟩ := cutMask H c S
  obtain ⟨T₀,U₂,Y₂,g₀,move₀,near₀,rec₀⟩ := left.front H trees zz tr zk ki ij ia
    num bank tail' m₀ mv₀.per mv₀.source ((chart.space _).mp (typed pair'.graphs.1 rz).2)
    pay₀ links₀ ei ej hit.1 cut
  obtain ⟨T₁,U₃,Y₃,g₁,move₁,near₁,rec₁⟩ := right'.front H trees zz tr zk ki ij ia
    num bank tail' m₁ mv₁.per mv₁.source ((chart.space _).mp (typed pair'.graphs.2 rt).2)
    pay₁ links₁ ei ej hit.1 cut
  obtain ⟨q,gq,rq,qy,qt⟩ := pair'.alignMask H hw num bank chart mask zk (trees.height.1 k ka)
    rz rt ((chart.space _).mpr move₀.target) ((chart.space _).mpr move₁.target) near₀ near₁
  exact ⟨T₀,T₁,U₂,U₃,Y₂,Y₃,q,r,c,B,g₀,g₁,
    ⟨qy,qt,move₀,move₁,fun _ xk => (zk _ xk).elim,g₀.1.1,g₁.1.1,hit.1,rec₀,rec₁⟩,
    gq,gr,fun _ xd => more _ (dc _ xd),hit,rq,cut⟩

theorem TailTest.restoreService (H : ZF V) (prod : StreamProduct w u v)
    (sect : TailTest w u v S h g₀ D A) (gr : maps r w w) (gt : maps t w w)
    (gx : maps x w w) (gy : maps y w w)
    (nw : n ∈ w) (dc : sub d c) (hit : Served w P l r c)
    (use' : ∀ r t, row P l r → PatchPair w u v d x y r t → row A n t)
    (ag : Locks u v B r q) (patch : PatchPair w u v d x y q t)
    (cut : ∀ j, j ∈ B ↔ j ∈ c ∧ j ∉ S) :
    Served w A n t c := by
  obtain ⟨s,rs⟩ := PatchPair.arbitrary H prod gx gy gr d
  have good := rs.serve H prod dc use' hit
  have both' := rs.both prod patch ag
  obtain ⟨_,_,_,_,_,_,sx,_⟩ := rs
  exact sect.serve H prod nw good (typed prod.fst sx).1 gt both'
    (fun _ jc js => (cut _).mpr ⟨jc,js⟩)

end IU4102.Native
