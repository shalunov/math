import IU4102MoveAtSplit
import IU4102JointRowService
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W X p I z o N e k i j c₃ c₀ c₁ c₂ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D₀ D₂
  D p₁ p₃ q₁ q₃ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}

/-- Realize an arbitrary finite request when the incoming banks fix
each index below the split. The first bank is retained, so the outgoing
joint banks still fix all these indices. -/
def FixedRowRealization (w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₂ : V) : Prop :=
  ∀ S₀ S U₀ U Y₀ Y s d h, PairWindow w a L W I z o N k V₀ V₁ D₀ D₂ S₀ S U₀ U Y₀ Y s d →
    JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U → FixesBelow U k → MarkBank w a L W S → h ∈ w →
    ∃ r Y' Z, maps r w w ∧ SameWord s r d ∧ Passes w D r ∧ val V₀ r Y' ∧ val V₁ r Z ∧
      ∀ b, b ∈ w → sub h b →
        ∃ B R Y₂ q, Grows w a L W S U B R ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧
          val V₀ q Y₀ ∧ val V₁ q Y₂ ∧ SameWord s q d ∧ DiagramMove w a L W R D₂ Y₂ ∧
          FullWindow k i j c₀ b h Y₂ Z

theorem FixedActionSections.realize (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (test : MiddleExtension w a L W i j c₀ p₀ p₁ p₃ q₃ q₁ D₂)
    (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (away : ApartRows c₀ c₂) (trial : PartTrials w a L W k i D₂ (Incident c₂))
    (sections : FixedActionSections w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₂) :
    FixedRowRealization w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₂ := by
  intro S₀ S U₀ U Y₀ Y s d h win joint fix marks hw'
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨h₀,w₀,free₀⟩ := marks.freeAfter H trees joint.right ka
  obtain ⟨h₁,w₁,free₁⟩ := marks.freeAfter H trees joint.right ia
  obtain ⟨h₂,w₂,h₀₂,h₁₂⟩ := jointLength H hw w₀ w₁
  obtain ⟨m,mw,h₂₃,hm⟩ := jointLength H hw w₂ hw'
  obtain ⟨l,lw,bound⟩ := finiteBlock H hw num bank k i j mw
  obtain ⟨l',lw',ll,dl⟩ := jointLength H hw lw win.length
  obtain ⟨r,Y',Z,gr,sr,pass,ry,rz,_,keep⟩ := sections _ _ _ _ _ _ _ joint fix win.move₀ win.move₁
    win.code₀ win.code₁ lw' mw
  refine ⟨r,Y',Z,gr,sr.cut dl,pass,ry,rz,?_⟩
  intro b bw hb
  have raw := (chart.space _).mp (typed full.graphs.2 rz).2
  have near := (full.keep _ _ _ _ _ _ _ win.code₀ win.code₁ ry rz lw (sr.cut ll)).2
  obtain ⟨T,edit⟩ := chart.truncate H trees num bank ki ij ia hw' win.move₁.target raw
  obtain ⟨Q,raw',fit,upper,read⟩ := edit.restore (S := S) H trees num bank ki ij ia bw mw
    win.move₁ raw
    (fun t mt => h₂₃ _ (h₀₂ _ (Classical.byContradiction fun no => free₀ t no mt)))
    (fun t mt => h₂₃ _ (h₁₂ _ (Classical.byContradiction fun no => free₁ t no mt)))
    hm bound near keep hb c₀
  obtain ⟨A,R,Y₂,step,banks,new',rect,_⟩ :=
    fit.rectangle H trees zz tr ki ij ia mid test joint away trial marks win.move₁
      raw' bw bw upper
  have same := banks.transport H trees ka ki ij wing mid win.move₀ new' seed
  have near' := win.win₁.near H win.move₁ new' step.2.2.2
  have refl : Near w I z o N d Y₀ Y₀ := by
    intro _ _ _ _ _ _ _ _ l r
    cases win.move₀.target.cellUnique l r
    exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨q,_,word,qy,qz⟩ := full.reopen _ _ _ _ _ _ win.code₀ win.code₁
    (typed full.graphs.1 win.code₀).2 ((chart.space _).mpr new'.target) same win.length refl near'
  exact ⟨A,R,Y₂,q,step,banks,qy,qz,word,new',read _ rect⟩

def FixedJointService (w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅ D D₀ D₁ : V) : Prop :=
  ∀ S₀ S₁ U₀ U₁ Y₀ Y₁ s d,
    PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d →
    JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U₁ → FixesBelow U₁ k → MarkBank w a L W S₀ → MarkBank w a L W S₁ →
    ∀ n, n ∈ w →
    ∃ T₀ T₁ U₂ U₃ Y₂ Y₃ q c,
      Grows w a L W S₀ U₀ T₀ U₂ ∧ Grows w a L W S₁ U₁ T₁ U₃ ∧
      JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₂ U₃ ∧ FixesBelow U₃ k ∧
      PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ T₀ T₁ U₂ U₃ Y₂ Y₃ q c ∧
      maps q w w ∧ SameWord s q d ∧ Served w D n q c

theorem FixedRowRealization.service (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (realize : FixedRowRealization w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₂)
    (tests : RealTests w D) (events : RowEvents w k i j c₀ V₁ D) :
    FixedJointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ D D₀ D₂ := by
  intro S₀ S U₀ U Y₀ Y s d win joint fix m₀ m₁ n nw
  obtain ⟨h,hw',look⟩ := events n nw
  obtain ⟨r,_,Z,_,_,pass,_,rz,put⟩ :=
    realize _ _ _ _ _ _ _ _ _ win joint fix m₁ hw'
  obtain ⟨b,bw,hb,suff⟩ := look r Z rz (pass n nw)
  obtain ⟨B,R,Y₂,q,step,banks,qy,qz,word,mv,read⟩ := put b bw hb
  obtain ⟨A',na',qa⟩ := suff _ _ qz read
  obtain ⟨b',bw',stay⟩ := (typed tests na').2.2.1 q qa
  obtain ⟨c,cw,_,bc⟩ := jointLength H trees.nats win.length bw'
  obtain ⟨T₀,t₀,more₀,rec₀⟩ := m₀.recordWindow H trees num bank win.move₀ cw
  obtain ⟨T₁,t₁,more₁,rec₁⟩ := step.1.recordWindow H trees num bank mv cw
  have fixed : FixesBelow R k := fun j m n jk mn =>
    fix j m n jk ((joint.prefixBank j jk m n).mp ((banks.prefixBank j jk m n).mpr mn))
  refine ⟨T₀,T₁,U₀,R,Y₀,Y₂,q,c,⟨t₀,joint.left,more₀,fun _ _ _ _ h => h⟩,
    ⟨t₁,banks.right,step.2.2.1.chain more₁,step.2.2.2⟩,banks,fixed,
    ⟨qy,qz,win.move₀,mv,banks.prefixBank,t₀.1,t₁.1,cw,rec₀,rec₁⟩,
    (typed full.graphs.1 qy).1,word,cw,?_⟩
  exact fun v gv qv => ⟨A',na',stay _ gv (qv.cut bc)⟩

#print axioms FixedActionSections.realize
#print axioms FixedRowRealization.service
end IU4102.Native
