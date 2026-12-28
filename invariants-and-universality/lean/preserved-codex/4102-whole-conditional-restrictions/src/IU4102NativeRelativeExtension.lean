import IU4102NativeRelativeProject
import IU4102JointExtend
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

def RelativeOuterExtension (w a L W I z o N k p₄ p₅ D D₀ D₁ : V) : Prop :=
  ∀ S₀ S₁ U₀ U₁ Y₀ Y₁ s d,
    PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d →
    MarkBank w a L W S₀ → MarkBank w a L W S₁ → FixesBelow U₀ k → FixesBelow U₁ k →
    ∀ n j₀ j₁ x₀ x₁ y₀ y₁ b, n ∈ w → j₀ ∈ a → j₁ ∈ a → x₀ ∈ w → x₁ ∈ w →
      y₀ ∈ w → y₁ ∈ w → b ∈ w →
    ∃ T₀ T₁ U₂ U₃ Y₂ Y₃ q c,
      Grows w a L W S₀ U₀ T₀ U₂ ∧ Grows w a L W S₁ U₁ T₁ U₃ ∧
      BothWays T₀ U₂ j₀ x₀ y₀ ∧ BothWays T₁ U₃ j₁ x₁ y₁ ∧
      PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ T₀ T₁ U₂ U₃ Y₂ Y₃ q c ∧
      FixesBelow U₂ k ∧ FixesBelow U₃ k ∧ maps q w w ∧ SameWord s q d ∧ sub d c ∧ sub b c ∧ Served w D n q c ∧
      ∀ A j l, sub l d → Served w A j s l → Served w A j q c

set_option maxHeartbeats 1700000 in
theorem RelativeCandidates.relativeSections (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (tail' : OutsideRows w I z o N k i j S) (left : PostCopy w a L W k i j l p₂ e₂ D₀) (right' : PostCopy w a L W k i j l p₃ e₃ D₁)
    (sect : TailTest w u v S h g₀ D A) (tests : PatchTests w u v A P) (gp : RealTests w P) (strong : ∀ x, Passes w M x → Passes w P x)
    (choices : RelativeCandidates w a L W I z o N k u v p₄ p₅ M t f D₀ D₁ r)
    (start : PhysicalRelativeStart w a L W I z o N k u v p₄ p₅ D₀ D₁ r)
    (pre : RawBelow D₀ D₁ k) :
    RelativeOuterExtension w a L W I z o N k p₄ p₅ A D₀ D₁ := by
  have hw := trees.nats
  have prod := pair'.splice.product
  intro S₀ S₁ U₀ U₁ Y₀ Y₁ s d win m₀ m₁ fix₀ fix₁ n j₀ j₁ x₀ x₁ y₀ y₁ b nw ja jb xw xv yw yv bw
  obtain ⟨h',hw',dh,bh⟩ := jointLength H hw win.length bw
  obtain ⟨L₀,L₁,o₀,o₁,i₀,i₁,win'⟩ := win.grow H trees num bank m₀ m₁ hw'
  have gs := (typed pair'.graphs.1 win'.code₀).1
  obtain ⟨x,sx⟩ := total prod.fst gs
  obtain ⟨y,sy⟩ := total prod.snd gs
  obtain ⟨n',nw',use'⟩ := tests n h' x y nw hw' (typed prod.fst sx).2 (typed prod.snd sy).2
  obtain ⟨s',_,start'⟩ := start _ _ _ _ win.move₀ win.move₁ win.prefixEq
  obtain ⟨moved,record⟩ := start' h' hw'
  have cite : CitesBottom w I z o N k u v r s' U₀ U₁ h' := by
    intro x y l m rx ry sl sm
    obtain ⟨a₀,a₁⟩ := moved x y l m rx ry sl sm
    exact ⟨a₀.toSlotDigits H trees num bank win.move₀.per fix₀ (typed prod.fst rx).2,
      a₁.toSlotDigits H trees num bank win.move₁.per fix₁ (typed prod.snd ry).2⟩
  obtain ⟨B₀,B₁,b₀,b₁,inc₀,inc₁,canon⟩ := record L₀ L₁ o₀ o₁
  obtain ⟨G₀,mk₀,more₀,ways₀⟩ := b₀.track H trees canon.move₀.per ja xw yw
  obtain ⟨G₁,mk₁,more₁,ways₁⟩ := b₁.track H trees canon.move₁.per jb xv yv
  have ref' := choices.markedAtFixedLower H trees num bank chart mask pair'
    (trees.height.1 _ ia _ (succMem ki)) start canon cite fix₀ fix₁ mk₀ mk₁ more₀ more₁
    (win.move₀.per.still k G₀) (win.move₁.per.still k G₁)
  obtain ⟨T₀,T₁,U₂,U₃,Y₂,Y₃,q',r',c,B,gr₀,gr₁,out,next₀,next₁,_,gr,hc,hit,ag,cut⟩ :=
    ref'.projectAtFixedLower H trees zz tr ki ij ia num bank chart mask pair' tail' left right'
      fix₀ fix₁ pre mk₀ mk₁ gp strong nw'
  have add₀ : Grows w a L W L₀ U₀ G₀ U₀ :=
    ⟨mk₀,win.move₀.per,inc₀.chain more₀,fun _ _ _ _ z => z⟩
  have add₁ : Grows w a L W L₁ U₁ G₁ U₁ :=
    ⟨mk₁,win.move₁.per,inc₁.chain more₁,fun _ _ _ _ z => z⟩
  have incL := add₀.chain gr₀
  have incR := add₁.chain gr₁
  have near₀ := win'.win₀.near H win.move₀ out.move₀ incL.2.2.2
  have near₁ := win'.win₁.near H win.move₁ out.move₁ incR.2.2.2
  obtain ⟨t',gt,same,patch,ty,tz⟩ := pair'.restoreAtAnyRank H hw num bank chart hw'
    sx sy win.code₀ win.code₁ near₀ near₁ out.code₀ out.code₁
  have yes := sect.restoreService H prod gr gt (typed prod.fst sx).2 (typed prod.snd sy).2
    nw hc hit use' ag patch cut
  have old₀ : Grows w a L W S₀ U₀ L₀ U₀ := ⟨o₀,win.move₀.per,i₀,fun _ _ _ _ h => h⟩
  have old₁ : Grows w a L W S₁ U₁ L₁ U₁ := ⟨o₁,win.move₁.per,i₁,fun _ _ _ _ h => h⟩
  have dc : sub d c := fun _ xd => hc _ (dh _ xd)
  exact ⟨T₀,T₁,U₂,U₃,Y₂,Y₃,t',c,old₀.chain incL,old₁.chain incR,
    gr₀.bothWays ways₀,gr₁.bothWays ways₁,
    ⟨ty,tz,out.move₀,out.move₁,out.prefixEq,out.closed₀,out.closed₁,out.length,out.win₀,out.win₁⟩,
    next₀,next₁,gt,same.cut dh,dc,fun _ xb => hc _ (bh _ xb),yes,
    fun _ _ _ bd old => old.prolong (same.cut dh) bd dc out.length⟩

#print axioms RelativeCandidates.relativeSections
end IU4102.Native
