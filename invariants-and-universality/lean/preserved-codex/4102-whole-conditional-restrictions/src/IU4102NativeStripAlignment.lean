import IU4102NativePayloadSections
import IU4102NativePhysicalStart
import IU4102NativeLabelProfile
import IU4102LockCitations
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



theorem PhysicalChart.keepStripAtAnyRank (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (bw : b ∈ w) (mask : ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j)
    (xd : val p x D) (yt : val p y T) (same : SameWord x y M) :
    KeepPayloads k b D T := by
  intro m v mb mv
  have raw := (chart.space _).mp (typed chart.fn yt).2
  have mw := (omegaOrd H hw).1 b bw m mb
  obtain ⟨r,mr⟩ := raw.cellAt ka mw
  obtain ⟨c,mc⟩ := bank.slot ka mw
  obtain ⟨h,gh,read⟩ := trialStream H hw num (typed chart.fn xd).1 (bank.typeOf mc).2.2
  have src := (read _).mpr rfl
  have dst : TrialStream w I z o y c h := by
    refine ⟨gh,?_⟩
    intro n t
    rw [src.2]
    apply and_congr_right
    intro nw
    obtain ⟨j,pos⟩ := bank.position H hw num ka mw nw
    exact (pos.digit H hw num bank mc x t).trans ((same _ t ((mask _).mpr ⟨m,n,mb,pos⟩)).trans
      (pos.digit H hw num bank mc y t).symm)
  have srcC := (chart.cell bank xd mc).mp mv
  have dstC := (chart.cell bank yt mc).mp mr
  have eq := srcC.eqOfProfile H dstC (fun n nw => by
    have dEq (v : V) : TrialDigit w I z o x c n v ↔ TrialDigit w I z o y c n v :=
      ⟨fun xv => (((src.2 n v).symm.trans (dst.2 n v)).mp ⟨nw,xv⟩).2,
        fun yv => (((src.2 n v).symm.trans (dst.2 n v)).mpr ⟨nw,yv⟩).2⟩
    have zEq : ZeroTrial w I z o x c n ↔ ZeroTrial w I z o y c n :=
      exists_congr fun v => and_congr_left' (dEq v)
    exact ⟨(srcC.zero nw).trans (zEq.trans (dstC.zero nw).symm),
      fun lk v => ((srcC.atLimit lk).2 n v).trans
        ((and_congr_right fun _ => dEq v).trans ((dstC.atLimit lk).2 n v).symm)⟩)
  exact eq.symm ▸ mr
theorem IndependentChart.keepStripAtAnyRank (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (bw : b ∈ w) (strip : ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j)
    (locks : Locks u v M q t) (q₀ : val p₄ q D₀) (q₁ : val p₅ q D₁)
    (t₀ : val p₄ t Y₀) (t₁ : val p₅ t Y₁) :
    KeepPayloads k b D₀ Y₀ ∧ KeepPayloads k b D₁ Y₁ := by
  let prod := pair'.splice.product
  obtain ⟨x,qx,xd⟩ := (pair'.fst _ _).mp q₀
  obtain ⟨y,qy⟩ := total prod.snd (typed prod.fst qx).1
  obtain ⟨x',tx,xt⟩ := (pair'.fst _ _).mp t₀
  obtain ⟨y',ty'⟩ := total prod.snd (typed prod.fst tx).1
  obtain ⟨l,ql,lD⟩ := (pair'.snd _ _).mp q₁
  obtain ⟨m,tm,mY⟩ := (pair'.snd _ _).mp t₁
  obtain ⟨sx,sy⟩ := locks _ _ _ _ qx qy tx ty'
  have left := (pair'.splice.atPair qx qy).mp ql
  have right' := (pair'.splice.atPair tx ty').mp tm
  have s : SameWord l m M := by
    intro j v jm
    obtain ⟨a,n,_,pos⟩ := (strip _).mp jm
    have no : j ∉ S' := fun js => noSelfMem H k ((pos.head num bank mask).mp js)
    exact (left.tail no v).trans ((sy j v jm).trans (right'.tail no v).symm)
  exact ⟨chart.keepStripAtAnyRank H trees.nats num bank ka bw strip xd xt sx,
    chart.keepStripAtAnyRank H trees.nats num bank ka bw strip lD mY s⟩
theorem SlotDigits.fillAtFixedLower (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (mask : ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j) (per : TreeAction w a L W U) (fix : FixesBelow U k)
    (gx : maps x w w) (gy : maps y w w) (motion : CodeMotion w I z o N L W U x t)
    (cites : SlotDigits w I z o N k U x y d) :
    ∃ l, maps l w w ∧ SameWord y l d ∧ SameWord t l M := by
  obtain ⟨l,gl,get⟩ := fixedHead H motion.1 M gy
  have mix := (get _).mpr rfl
  obtain ⟨g,lift'⟩ := liftGraph H num bank per trees
  have xt := (lift'.read x t).mpr ⟨gx,motion⟩
  refine ⟨l,gl,?_,mix.head⟩
  intro j v jd
  by_cases jm : j ∈ M
  · obtain ⟨l',n,_,pos⟩ := (mask _).mp jm
    obtain ⟨b',bw,lb⟩ := trees.nats.1.2 _ (pos.extent bank).2.2.1
    obtain ⟨h,fit,send⟩ := per.stripHistory H trees (pos.extent bank).2.1 bw
    obtain ⟨m,lm⟩ := total fit.1 (succMem lb)
    obtain ⟨c,atC⟩ := bank.position H trees.nats num (pos.extent bank).2.1 (typed fit.1 lm).2 pos.1
    exact (cites _ _ _ _ _ v jd pos (send _ _ lm) atC).trans
      ((lift'.stripReadAtFixedLower H trees num bank per fix send xt lm pos atC v).symm.trans (mix.head j v jm))
  exact (mix.tail jm v).symm

theorem CitesBottom.alignAtFixedLower (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (prod : StreamProduct w u v) (mask : ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j) (cites : CitesBottom w I z o N k u v r s U₀ U₁ d)
    (per₀ : TreeAction w a L W U₀) (per₁ : TreeAction w a L W U₁)
    (fix₀ : FixesBelow U₀ k) (fix₁ : FixesBelow U₁ k)
    (rx : val u r x) (ry : val v r y)
    (mx : CodeMotion w I z o N L W U₀ x x₀) (my' : CodeMotion w I z o N L W U₁ y x₁)
    (q₀ : val u q x₀) (q₁ : val v q x₁) (gs : maps s w w) (dw : d ∈ w) :
    ∃ s', maps s' w w ∧ SameWord s s' d ∧ Locks u v M q s' := by
  obtain ⟨l,sl⟩ := total prod.fst gs
  obtain ⟨m,sm⟩ := total prod.snd gs
  obtain ⟨left,right'⟩ := cites _ _ _ _ rx ry sl sm
  obtain ⟨l',gl,ll,xl⟩ := left.fillAtFixedLower H trees num bank mask per₀ fix₀ (typed prod.fst rx).2 (typed prod.fst sl).2 mx
  obtain ⟨m',gm,mm,ym⟩ := right'.fillAtFixedLower H trees num bank mask per₁ fix₁ (typed prod.snd ry).2 (typed prod.snd sm).2 my'
  obtain ⟨s',sl',sm'⟩ := prod.pair _ _ gl gm
  refine ⟨s',(typed prod.fst sl').1,(prod.prefixEq _ _ _ _ _ _ _ sl sm sl' sm' dw).mpr ⟨ll,mm⟩,?_⟩
  intro x' y' l₀ l₁ qx qy s₀ s₁
  cases unique prod.fst q₀ qx
  cases unique prod.snd q₁ qy
  cases unique prod.fst sl' s₀
  cases unique prod.snd sm' s₁
  exact ⟨xl,ym⟩


#print axioms IndependentChart.keepStripAtAnyRank
#print axioms CitesBottom.alignAtFixedLower
end IU4102.Native
