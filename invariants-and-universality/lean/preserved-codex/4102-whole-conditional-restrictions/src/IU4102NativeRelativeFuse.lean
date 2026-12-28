import IU4102NativeTraceBlock
import IU4102NativeRelativeExtension
import IU4102MatchFuse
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


def FixedPrefixBanks (w N u v k r : V) : Prop :=
  ∃ t b c U R, val v r t ∧ val u t b ∧ val v t c ∧
    ActionPair w N u v U b ∧ ActionPair w N u v R c ∧ FixesBelow U k ∧ FixesBelow R k

def fixedPrefixBanksF (w N u v k r : Nat) : F :=
  (ex (ex (ex (ex (ex (both (valF (v+5) (r+5) 4)
    (both (valF (u+5) 4 3)
    (both (valF (v+5) 4 2)
    (both (actionPairF (w+5) (N+5) (u+5) (v+5) 1 3)
    (both (actionPairF (w+5) (N+5) (u+5) (v+5) 0 2)
    (both (fixesBelowF 1 (k+5)) (fixesBelowF 0 (k+5)))))))))))))

theorem fixedPrefixBanksS (ρ : Nat → V) (w N u v k r : Nat) :
    sat (fixedPrefixBanksF w N u v k r) ρ ↔ FixedPrefixBanks (ρ w) (ρ N) (ρ u) (ρ v) (ρ k) (ρ r) := by
  simp only [fixedPrefixBanksF,FixedPrefixBanks,exS,andS,valS,actionPairS,fixesBelowS,push]

theorem ActionPair.fixesFrom (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (prod : StreamProduct w u v) (act : TreeAction w a L W U)
    (p : ActionPair w N u v U b) (q : ActionPair w N u v R b) (fix : FixesBelow R k) :
    FixesBelow U k := by
  intro r m n rk mn
  obtain ⟨ra,mw,_⟩ := act.types mn
  exact fix _ _ _ rk ((p.sameSlot num bank prod q ra mw).mp mn)

def FixedWindow (w N u v k P Q : V) : Prop :=
  ∀ r, r ∈ Q ↔ r ∈ P ∧ FixedPrefixBanks w N u v k r

theorem fixedWindow (H : ZF V) (w N u v k P : V) : ∃ Q, FixedWindow w N u v k P Q :=
  sep H P (FixedPrefixBanks w N u v k) (fixedPrefixBanksF 1 2 3 4 5 0)
    (push w (push N (push u (push v fun _ => k)))) (by intro; simp only [fixedPrefixBanksS,push])

theorem FixedWindow.pack (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (H : ZF V) (prod : StreamProduct w u v) (relative : FixedWindow w N u v k P Q)
    (spec : CodedWindow w a L W N u v k p₄ p₅ D₀ D₁ P)
    (win : PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d)
    (gs : maps s w w) (fix₀ : FixesBelow U₀ k) (fix₁ : FixesBelow U₁ k) :
    ∃ r t b c, r ∈ Q ∧ val u r s ∧ val v r t ∧ val u t b ∧ val v t c ∧
      ActionPair w N u v U₀ b ∧ ActionPair w N u v U₁ c := by
  obtain ⟨r,t,b,c,rp,rs,rt,tb,tc,left,right'⟩ := spec.pack num bank H prod win gs
  exact ⟨r,t,b,c,(relative _).mpr ⟨rp,t,b,c,U₀,U₁,rt,tb,tc,left,right',fix₀,fix₁⟩,
    rs,rt,tb,tc,left,right'⟩

set_option maxHeartbeats 900000 in
theorem FixedWindow.dense (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (pair' : RawChart w X p₄ p₅) (ka : k ∈ a) (raw₀ : RawAddressData w a D₀) (raw₁ : RawAddressData w a D₁)
    (relative : FixedWindow w N u v k P Q)
    (spec : CodedWindow w a L W N u v k p₄ p₅ D₀ D₁ P)
    (pull : ∀ n r, n ∈ w → maps r w w → (row A n r ↔ ∃ s, val u r s ∧ row D n s))
    (ext' : RelativeOuterExtension w a L W I z o N k p₄ p₅ D D₀ D₁) : DenseAt w Q A := by
  intro r d n rp dw nw
  obtain ⟨rp₀,guard⟩ := (relative _).mp rp
  obtain ⟨⟨_,s,t,b,c,Y,Z,rs,rt,tb,tc,sy,sz,⟨U₀,per₀,left,acts₀⟩,⟨U₁,per₁,right',acts₁⟩⟩,pre⟩ :=
    (spec _).mp rp₀
  have mv₀ : DiagramMove w a L W U₀ D₀ Y :=
    ⟨per₀,raw₀,(chart.space _).mp (typed pair'.1 sy).2,acts₀⟩
  have mv₁ : DiagramMove w a L W U₁ D₁ Z :=
    ⟨per₁,raw₁,(chart.space _).mp (typed pair'.2 sz).2,acts₁⟩
  obtain ⟨S₀,m₀,lock₀,rec₀⟩ := mv₀.lockAll H trees num bank dw
  obtain ⟨S₁,m₁,lock₁,rec₁⟩ := mv₁.lockAll H trees num bank dw
  have win : PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y Z s d :=
    ⟨sy,sz,mv₀,mv₁,pre.agree num bank prod rt tb tc per₀ per₁ left right',m₀.1,m₁.1,dw,rec₀,rec₁⟩
  obtain ⟨t',b',c',U',R',rt',tb',tc',l',r',f₀,f₁⟩ := guard
  cases unique prod.snd rt rt'
  cases unique prod.fst tb tb'
  cases unique prod.snd tc tc'
  have fix₀ := left.fixesFrom num bank prod per₀ l' f₀
  have fix₁ := right'.fixesFrom num bank prod per₁ r' f₁
  obtain ⟨_,_,_,_,_,_,q,h,gr₀,gr₁,_,_,out,next₀,next₁,gq,sq,_,_,hit,_⟩ :=
    ext' _ _ _ _ _ _ _ _ win m₀ m₁ fix₀ fix₁ n k k n n n n d nw ka ka nw nw nw nw dw
  obtain ⟨r₂,t₂,b₂,c₂,rp',rq,rt₂,tb₂,tc₂,left',right''⟩ := relative.pack num bank H prod spec out gq next₀ next₁
  have bb := left.stable H trees.nats prod left' dw gr₀ lock₀
  have cc := right'.stable H trees.nats prod right'' dw gr₁ lock₁
  have tt := (prod.prefixEq _ _ _ _ _ _ _ tb tc tb₂ tc₂ dw).mpr ⟨bb,cc⟩
  exact ⟨r₂,h,rp',(prod.prefixEq _ _ _ _ _ _ _ rs rt rq rt₂ dw).mpr ⟨sq,tt⟩,
    hit.project prod pull rq nw⟩


theorem RelativeOuterExtension.fuse (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (raw₀ : RawAddressData w a D₀) (raw₁ : RawAddressData w a D₁)
    (ad : AD w) (ka : k ∈ a)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pre : RawBelow D₀ D₁ k)
    (ext' : RelativeOuterExtension w a L W I z o N k p₄ p₅ D D₀ D₁) :
    MeetsByIndex w a L W p₄ p₅ D D₀ D₁ := by
  obtain ⟨P,spec⟩ := codedWindow H w a L W N u v k p₄ p₅ D₀ D₁
  obtain ⟨Q,relative⟩ := fixedWindow H w N u v k P
  obtain ⟨A,pull⟩ := pullComponents H w u D
  have prod := pair'.splice.product
  have dense := relative.dense H trees num bank chart prod pair'.graphs ka raw₀ raw₁ spec pull ext'
  obtain ⟨U,act,id'⟩ := identityAction H w a L W
  obtain ⟨d,dw,empty⟩ := trees.nats.1.1
  have cl : ParentsClosed w a L W d := by
    rintro i m _ _ ⟨_,⟨t,td,_⟩,_⟩
    exact (empty t td).elim
  have m₀ := identityActualDiagram H trees act id' raw₀
  have m₁ := identityActualDiagram H trees act id' raw₁
  obtain ⟨s,sd,st⟩ := (pair'.coverage H trees.nats num bank chart mask
    (trees.height.1 _ ka) D₀ D₁).mpr ⟨(chart.space _).mpr raw₀,(chart.space _).mpr raw₁,pre⟩
  have win : PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ d d U U D₀ D₁ s d :=
    ⟨sd,st,m₀,m₁,fun _ _ _ _ => Iff.rfl,cl,cl,dw,
      fun l _ _ _ ld => (empty _ ld).elim,fun l _ _ _ ld => (empty _ ld).elim⟩
  have fix : FixesBelow U k := fun j m n _ => id' j m n
  obtain ⟨x,_,_,_,xp,_⟩ := relative.pack num bank H prod spec win (typed pair'.graphs.1 sd).1 fix fix
  obtain ⟨r,gr,pass,limit⟩ := dense.branch H trees.nats ad
    (fun _ y => ((spec _).mp ((relative _).mp y).1).1.1) ⟨x,xp⟩
  refine spec.close H trees num bank chart pair' raw₀ raw₁ pull gr pass ?_
  intro d dw
  obtain ⟨y,yq,yr⟩ := limit d dw
  exact ⟨y,((relative _).mp yq).1,yr⟩
#print axioms RelativeOuterExtension.fuse
end IU4102.Native
