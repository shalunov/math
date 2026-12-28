import IU4102NativeRelativeFuse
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


def FixedOrbitCluster (w a L W I z o N D Z x y k : V) : Prop :=
  ∀ d, d ∈ w → ∃ U R p q Y, DiagramMove w a L W U D Y ∧ FixesBelow U k ∧ Mirrors U R ∧
    Tape w N U p ∧ Tape w N R q ∧ SameWord p x d ∧ SameWord q y d ∧ Near w I z o N d Y Z

theorem FixedOrbitCluster.reindex (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (raw : RawAddressData w a D) (zx : Z ∈ X)
    (gx : maps x w w) (gy : maps y w w)
    (cl : FixedOrbitCluster w a L W I z o N D Z x y k) :
    ∃ U, DiagramMove w a L W U D Z ∧ FixesBelow U k := by
  have hw := trees.nats
  have both' : TapeCluster w a L W N x y := by
    intro d dw
    obtain ⟨U,R,p,q,_,mv,_,rev,fwd,back,px,qy,_⟩ := cl d dw
    exact ⟨U,R,p,q,mv.per,rev,fwd,back,px,qy⟩
  obtain ⟨U,act,law⟩ := both'.action H hw num bank gx gy
  obtain ⟨Y,raw',ev⟩ := act.diagram H trees raw
  have mv : DiagramMove w a L W U D Y := ⟨act,raw,raw',(ev Y).mpr rfl⟩
  have eq : Y = Z := by
    apply chart.extNear H hw num bank ((chart.space _).mpr raw') zx
    intro j i t n v s jw pos tv ts
    obtain ⟨_,ia,tw,nw⟩ := pos.extent bank
    obtain ⟨c,cw,support⟩ := mv.rungSupport H trees bank ia tw nw
    obtain ⟨S,cover⟩ := boundedMarking H bank c
    obtain ⟨j',jw',jj'⟩ := hw.1.2 _ jw
    obtain ⟨d,dw,cd,jd⟩ := jointLength H hw cw jw'
    obtain ⟨U',_,_,_,Y',new',_,_,fwd,_,px,_,near⟩ := cl d dw
    have keep : KeepsAssignments S U U' := by
      intro r m l sm ml
      obtain ⟨b,mb,bc⟩ := (cover _ _).mp sm
      obtain ⟨b',mb',bl⟩ := (law _ _ _).mp ml
      cases bank.single mb mb'
      exact (fwd.slot num bank mb).mp ((px _ _ (cd _ bc)).mpr bl)
    obtain ⟨v',tv'⟩ := new'.target.cellAt ia tw
    have lhs := (support S cover).preserve H mv new' keep tv tv'
    have rhs := near _ _ _ _ _ _ (jd _ (succMem jj')) pos tv' ts
    exact ⟨lhs.1.trans rhs.1,fun li b => (lhs.2 li b).trans (rhs.2 li b)⟩
  refine ⟨U,eq ▸ mv,?_⟩
  intro r m n rk mn
  obtain ⟨c,mc,cn⟩ := (law _ _ _).mp mn
  obtain ⟨d,dw,cd⟩ := hw.1.2 _ (bank.typeOf mc).2.2
  obtain ⟨W,_,p,_,_,_,fix,_,tape,_,px,_,_⟩ := cl d dw
  exact fix _ _ _ rk ((tape.slot num bank mc).mp ((px c n (succMem cd)).mpr cn))


set_option maxHeartbeats 1200000 in
theorem FixedWindow.close (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (raw₀ : RawAddressData w a D₀) (raw₁ : RawAddressData w a D₁)
    (relative : FixedWindow w N u v k P Q)
    (spec : CodedWindow w a L W N u v k p₄ p₅ D₀ D₁ P)
    (pull : ∀ n r, n ∈ w → maps r w w → (row A n r ↔ ∃ s, val u r s ∧ row D n s))
    (gr : maps r w w) (pass : Passes w A r)
    (limit : ∀ d, d ∈ w → ∃ y, y ∈ Q ∧ SameWord y r d) :
    ∃ s Z₀ Z₁ U₀ U₁, maps s w w ∧ Passes w D s ∧
      val p₄ s Z₀ ∧ val p₅ s Z₁ ∧ DiagramMove w a L W U₀ D₀ Z₀ ∧ DiagramMove w a L W U₁ D₁ Z₁ ∧
      FixesBelow U₀ k ∧ FixesBelow U₁ k := by
  have prod := pair'.splice.product
  obtain ⟨s,rs⟩ := total prod.fst gr
  obtain ⟨t,rt⟩ := total prod.snd gr
  have gs := (typed prod.fst rs).2
  have gt := (typed prod.snd rt).2
  obtain ⟨b,tb⟩ := total prod.fst gt
  obtain ⟨c,tc⟩ := total prod.snd gt
  obtain ⟨x₀,bx⟩ := total prod.fst (typed prod.fst tb).2
  obtain ⟨y₀,by'⟩ := total prod.snd (typed prod.fst tb).2
  obtain ⟨x₁,cx⟩ := total prod.fst (typed prod.snd tc).2
  obtain ⟨y₁,cy⟩ := total prod.snd (typed prod.snd tc).2
  obtain ⟨Z₀,sz₀⟩ := total pair'.graphs.1 gs
  obtain ⟨Z₁,sz₁⟩ := total pair'.graphs.2 gs
  have left := (typed pair'.graphs.1 sz₀).2
  have right' := (typed pair'.graphs.2 sz₁).2
  have clusters : FixedOrbitCluster w a L W I z o N D₀ Z₀ x₀ y₀ k ∧ FixedOrbitCluster w a L W I z o N D₁ Z₁ x₁ y₁ k := by
    unfold FixedOrbitCluster
    rw [← forall_and]
    intro d
    rw [← forall_and]
    intro dw
    obtain ⟨r',in',word⟩ := limit d dw
    obtain ⟨rp,guard⟩ := (relative _).mp in'
    obtain ⟨s',t',b',c',Y₀,Y₁,rs',rt',tb',tc',sy₀,sy₁,pack₀,pack₁⟩ := ((spec _).mp rp).1.2
    obtain ⟨ss,tt⟩ := (prod.prefixEq _ _ _ _ _ _ _ rs' rt' rs rt dw).mp word
    obtain ⟨bb,cc⟩ := (prod.prefixEq _ _ _ _ _ _ _ tb' tc' tb tc dw).mp tt
    obtain ⟨near₀,near₁⟩ := pair'.nearPair H trees.nats num bank chart sy₀ sy₁ sz₀ sz₁ dw ss
    obtain ⟨t'',b'',c'',U,R,rt'',tb'',tc'',a₀,a₁,f₀,f₁⟩ := guard
    cases unique prod.snd rt' rt''
    cases unique prod.fst tb' tb''
    cases unique prod.snd tc' tc''
    obtain ⟨V₀,per₀,p₀,m₀⟩ := pack₀
    obtain ⟨V₁,per₁,p₁,m₁⟩ := pack₁
    have keep₀ := p₀.fixesFrom num bank prod per₀ a₀ f₀
    have keep₁ := p₁.fixesFrom num bank prod per₁ a₁ f₁
    obtain ⟨R₀,P₀,Q₀,bP,bQ,mir₀,fwd₀,back₀⟩ := p₀
    obtain ⟨R₁,P₁,Q₁,cP,cQ,mir₁,fwd₁,back₁⟩ := p₁
    obtain ⟨wp,wq⟩ := (prod.prefixEq _ _ _ _ _ _ _ bP bQ bx by' dw).mp bb
    obtain ⟨vp,vq⟩ := (prod.prefixEq _ _ _ _ _ _ _ cP cQ cx cy dw).mp cc
    exact ⟨⟨V₀,R₀,P₀,Q₀,Y₀,⟨per₀,raw₀,(chart.space _).mp (typed pair'.graphs.1 sy₀).2,m₀⟩,
        keep₀,mir₀,fwd₀,back₀,wp,wq,near₀⟩,
      ⟨V₁,R₁,P₁,Q₁,Y₁,⟨per₁,raw₁,(chart.space _).mp (typed pair'.graphs.2 sy₁).2,m₁⟩,
        keep₁,mir₁,fwd₁,back₁,vp,vq,near₁⟩⟩
  obtain ⟨U₀,m₀,f₀⟩ := clusters.1.reindex H trees num bank chart raw₀ left
    (typed prod.fst bx).2 (typed prod.snd by').2
  obtain ⟨U₁,m₁,f₁⟩ := clusters.2.reindex H trees num bank chart raw₁ right'
    (typed prod.fst cx).2 (typed prod.snd cy).2
  refine ⟨s,Z₀,Z₁,U₀,U₁,gs,?_,sz₀,sz₁,m₀,m₁,f₀,f₁⟩
  intro n nw
  obtain ⟨s',rs',hit⟩ := (pull _ _ nw gr).mp (pass _ nw)
  exact unique prod.fst rs' rs ▸ hit

#print axioms FixedWindow.close
end IU4102.Native
