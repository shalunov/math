import IU4102LockedMotion
import IU4102FrozenMotion
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}
variable {h' f Y : V}

set_option maxHeartbeats 2300000 in
theorem FrozenMotion.locked (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ki : succ k i) (ij : succ i j)
    (jl : succ j l) (ia : i ∈ a)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (dx : D₀ ∈ X) (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (fixed : Stationary U₀) (diag : IdentityLabels w h)
    (gf : maps f w w) (fi : inj f) (gh : WingLabels w c₃ c₀ f g h') (fg : ApartRows f g)
    (one : LabelRead w I z o k h' D₀ x) (centre : LabelRead w I z o k f D₂ x)
    (motion : FrozenMotion w I z o X k i l c₀ h' f x V₀ V₁ D D₀ D₂) :
    LockedSections w a L W k i j l c₃ c₀ h p₀ e₂ e₀ U₀ V₀ V₁ D D₀ D₂ := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  have kj := (ij _).mpr (.inl (succMem ki))
  have kl := (jl _).mpr (.inl kj)
  have ik : i ≠ k := by intro e'; subst i; exact noSelfMem H k (succMem ki)
  intro U Y s A B d b n joint mv sa sb a0 yb dw bw nw
  have locked := (joint.lockedRows H trees chart ka ki ij ia wing mid fixed diag seed mv).extend ki ij yb
  obtain ⟨l₀,lw,all'⟩ := slotBound H hw num bank dw
  obtain ⟨c,cw,lc,bc⟩ := jointLength H hw lw bw
  obtain ⟨π,perm,get⟩ := joint.lockedMotion H trees num wing mid fixed ka gf fi mv centre cw
  obtain ⟨y,r,M,T,dig,ry,mx,tx,hm,ht,pr,yes⟩ := motion π perm.1
  obtain ⟨block,shared,wing'⟩ := get _ _ dig ry
  have left := wing' _ _ _ gh fg one
  have gy := ry.1
  obtain ⟨ax,bx,ok⟩ := (full.exactRange _ _).mp ⟨s,sa,sb⟩
  obtain ⟨_,sp₀⟩ := splitChart H hw num chart.space ax k gh.labels
  obtain ⟨_,sp⟩ := splitChart H hw num chart.space bx k gf
  obtain ⟨Y₁,yy₁⟩ := total sp₀.chart gy
  obtain ⟨Y₂,yy₂⟩ := total sp.chart gy
  have all'' : ∀ q i m n, q ∈ d → CellPosition w I z o N q i m n → m ∈ c ∧ n ∈ c :=
    fun _ _ _ _ qd pos => ⟨lc _ (all' _ _ _ _ qd pos).1,lc _ (all' _ _ _ _ qd pos).2⟩
  have left' := left.transfer (a0 k kl)
  obtain ⟨_,near₀⟩ := sp₀.fixedBlock H hw ka chart yy₁ cw
    (fun n t v _ => left' n t v) all''
  obtain ⟨marks,near⟩ := sp.fixedBlock H hw ka chart yy₂ cw
    (fun m t v mc mt mv' => block _ _ _ mc mt ((relReplace (yb k kj) m v).mpr mv')) all''
  have pair' := sp₀.typedPair H ka ki ij sp mid.common gh ok yy₁ yy₂
  have in₀ := (typed sp₀.chart yy₁).2
  have in₁ := (typed sp.chart yy₂).2
  have ry₂ := (chart.space _).mp in₁
  obtain ⟨t,_,st,ty₁,ty₂⟩ := full.reopen _ _ _ _ _ _ sa sb in₀ in₁ pair' dw near₀ near
  have midEq := ht.equalRowAtSplit H hw num ka gf gy ((chart.space _).mp tx)
    ry₂ (sp.produces ka yy₂)
  have wingEq := hm.equalRowAtSplit H hw num ka gh.labels gy ((chart.space _).mp mx)
    ((chart.space _).mp in₀) (sp₀.produces ka yy₁)
  have lock : Frozen w i c₀ l M T Y₁ Y₂ := by
    refine ⟨?_,?_,?_⟩
    · intro r rl f
      by_cases rk : r = k
      · exact rk.symm ▸ wingEq f
      exact (pr.1 _ rl rk f).symm.trans ((a0 _ rl f).trans (sp₀.away yy₁ rk f))
    · intro r ri f
      rcases (ki _).mp ri with rk|rfl
      · exact (pr.2.1 _ rk f).symm.trans
          ((locked.1 _ rk f).trans (sp.before H yy₂ _ rk f))
      exact midEq f
    intro m t mw inc
    exact (pr.2.2 _ _ mw inc).symm.trans ((locked.2.2 m t inc).trans
      (SameSplit.links (sp.away yy₂ ik) m t))
  obtain ⟨q,Z₀,Z,qz₀,qz,tq,pass,fr⟩ := yes t _ _ d ty₁ ty₂ lock dw
  have newlock : LockedRows k i c₀ D₂ Y₂ := by
    refine ⟨fun r rk v => (locked.1 _ rk v).trans (sp.before H yy₂ _ rk v),?_,
      fun m n inc => (locked.2.2 _ _ inc).trans (SameSplit.links (sp.away yy₂ ik) m n)⟩
    intro n v inc
    obtain ⟨u,un⟩ := inc
    have wn := (typed mid.common.labels un).2
    obtain ⟨t,nt⟩ := total gf wn
    have hold (r : V) (nr : rel D₂ k n r) : rel Y₂ k n r :=
      (sp.atSlot ka yy₂ nt).mpr (shared _ _ _ ⟨u,un⟩ nt nr)
    refine ⟨hold v,fun nv => ?_⟩
    obtain ⟨r,nr⟩ := mv.source.cellAt ka wn
    exact ry₂.cellUnique (hold r nr) nv ▸ nr
  have back : Frozen w i c₀ l Y₁ Y₂ Z₀ Z :=
    ⟨fun r rl v => (lock.1 _ rl v).symm.trans (fr.1 _ rl v),
      fun r ri v => (lock.2.1 _ ri v).symm.trans (fr.2.1 _ ri v),
      fun m t mw inc => (lock.2.2 _ _ mw inc).symm.trans (fr.2.2 _ _ mw inc)⟩
  refine ⟨q,Z₀,Z,st.trans tq,pass _ nw,qz₀,qz,?_,
    newlock.restore mv.source ((chart.space _).mp (typed full.graphs.2 qz).2) ki back,?_⟩
  · intro r rl v
    by_cases rk : r = k
    · subst r
      exact (left.equalRowAtSplit H hw num ka gh.labels gy ((chart.space _).mp dx)
        ((chart.space _).mp mx) hm _).trans (fr.1 _ rl v)
    exact (pr.1 _ rl rk v).trans (fr.1 _ rl v)
  intro m v mb mv'
  exact (relReplace (back.2.1 _ (succMem ki)) m v).mp
    (marks _ _ (bc _ mb) ((relReplace (yb _ kj) m v).mp mv'))

#print axioms FrozenMotion.locked
end IU4102.Native
