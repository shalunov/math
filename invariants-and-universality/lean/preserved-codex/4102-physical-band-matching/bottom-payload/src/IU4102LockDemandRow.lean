import IU4102LockMix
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



def StripPass (w I z o N k u v g D b h₀ h₁ n x : V) : Prop :=
  ∃ r t, val g x r ∧ StripMix w I z o N k b u v h₀ h₁ r t ∧ row D n t

def stripPassF (w I z o N k u v g D b h₀ h₁ n x : Nat) : F :=
  ex (ex (both (valF (g+2) (x+2) 1)
      (both (stripMixF (w+2) (I+2) (z+2) (o+2) (N+2) (k+2) (b+2) (u+2) (v+2) (h₀+2) (h₁+2) 1 0)
      (rowF (D+2) (n+2) 0))))

theorem stripPassS (ρ : Nat → V) (w I z o N k u v g D b h₀ h₁ n x : Nat) :
    sat (stripPassF w I z o N k u v g D b h₀ h₁ n x) ρ ↔
      StripPass (ρ w) (ρ I) (ρ z) (ρ o) (ρ N) (ρ k) (ρ u) (ρ v) (ρ g) (ρ D) (ρ b) (ρ h₀) (ρ h₁) (ρ n) (ρ x) := by
  simp only [stripPassF,StripPass,exS,andS,valS,stripMixS,rowS,push]

def DemandStrip (w a L W I z o N J k u v g D l x : V) : Prop :=
  ∀ n b h₀ h₁, ReadyStrip w a L W I z o J k l n b h₀ h₁ → StripPass w I z o N k u v g D b h₀ h₁ n x

def demandStripF (w a L W I z o N J k u v g D l x : Nat) : F :=
  .all (.all (.all (.all (.imp (readyStripF (w+4) (a+4) (L+4) (W+4) (I+4) (z+4) (o+4) (J+4) (k+4) (l+4) 3 2 1 0)
      (stripPassF (w+4) (I+4) (z+4) (o+4) (N+4) (k+4) (u+4) (v+4) (g+4) (D+4) 2 1 0 3 (x+4))))))

theorem demandStripS (ρ : Nat → V) (w a L W I z o N J k u v g D l x : Nat) :
    sat (demandStripF w a L W I z o N J k u v g D l x) ρ ↔
      DemandStrip (ρ w) (ρ a) (ρ L) (ρ W) (ρ I) (ρ z) (ρ o) (ρ N) (ρ J) (ρ k) (ρ u) (ρ v) (ρ g) (ρ D) (ρ l) (ρ x) := by
  simp only [demandStripF,DemandStrip,sat,readyStripS,stripPassS,push]

def StripRow (w a L W I z o N J k u v g D l T : V) : Prop :=
  ∀ x, x ∈ T ↔ maps x w w ∧ DemandStrip w a L W I z o N J k u v g D l x

def stripRowF (w a L W I z o N J k u v g D l T : Nat) : F :=
  .all (iffF (.mem 0 (T+1)) (both (mapsF 0 (w+1) (w+1))
    (demandStripF (w+1) (a+1) (L+1) (W+1) (I+1) (z+1) (o+1) (N+1) (J+1) (k+1) (u+1) (v+1) (g+1) (D+1) (l+1) 0)))

theorem stripRowS (ρ : Nat → V) (w a L W I z o N J k u v g D l T : Nat) :
    sat (stripRowF w a L W I z o N J k u v g D l T) ρ ↔
      StripRow (ρ w) (ρ a) (ρ L) (ρ W) (ρ I) (ρ z) (ρ o) (ρ N) (ρ J) (ρ k) (ρ u) (ρ v) (ρ g) (ρ D) (ρ l) (ρ T) := by
  simp only [stripRowF,StripRow,iffS,andS,sat,mapsS,demandStripS,push]

theorem StripRow.openDense (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i) (ia : i ∈ a) (zk : void k) (prod : StreamProduct w u v) (index : inj J)
    (op : OpenParam w g) (tests : RealTests w D) (lw : l ∈ w)
    (read : StripRow w a L W I z o N J k u v g D l T) :
    (∀ x, x ∈ T → maps x w w) ∧ RealOpen w T ∧ RealDense w T := by
  refine ⟨fun x xt => ((read x).mp xt).1,?_⟩
  by_cases req : ∃ n b h₀ h₁, ReadyStrip w a L W I z o J k l n b h₀ h₁
  · obtain ⟨n,b,h₀,h₁,ready⟩ := req
    obtain ⟨f,of',draw⟩ := ready.2.2.2.1.couple H trees num bank ki ia zk prod ready.2.2.2.2
    obtain ⟨p,pop,after⟩ := op.after H of'
    have put {x y : V} (xy : val p x y) (hit : row D n y) : x ∈ T := by
      refine (read x).mpr ⟨(typed pop.fn xy).1,?_⟩
      intro n' b' h' g' ready'
      obtain ⟨rfl,rfl,_,rfl,rfl⟩ := ready.1.unique num index ready'.1
      obtain ⟨r,xr,ry⟩ := (after _ _).mp xy
      exact ⟨r,y,xr,(draw _ _).mp ry,hit⟩
    constructor
    · intro x xt
      obtain ⟨r,t,xr,rt,hit⟩ := ((read _).mp xt).2 _ _ _ _ ready
      obtain ⟨d,dw,ok⟩ := pop.pullOpen tests ((after _ _).mpr ⟨r,xr,(draw _ _).mpr rt⟩) hit
      refine ⟨d,dw,?_⟩
      intro y gy same
      obtain ⟨z,yz⟩ := total pop.fn gy
      exact put yz (ok _ _ yz same)
    intro x d gx dw
    obtain ⟨y,z,yz,same,hit⟩ := pop.pullDense tests ready.2.1 gx dw
    exact ⟨y,(typed pop.fn yz).1,same,put yz hit⟩
  have all' {x : V} (gx : maps x w w) : x ∈ T :=
    (read x).mpr ⟨gx,fun _ _ _ _ fit => (req ⟨_,_,_,_,fit⟩).elim⟩
  exact ⟨fun _ _ => ⟨l,lw,fun _ gy _ => all' gy⟩,
    fun x d gx _ => ⟨x,gx,.refl _ _,all' gx⟩⟩


end IU4102.Native
