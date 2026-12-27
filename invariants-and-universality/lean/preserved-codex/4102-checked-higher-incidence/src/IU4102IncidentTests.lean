import IU4102RequestNumber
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



def LiveRequest (w I z o J Z l s b d h g : V) : Prop :=
  RequestCode I z o J l s b d h g ∧ Available w Z s ∧ b ∈ w ∧ d ∈ w ∧ maps h d w ∧ maps g d w

def liveRequestF (w I z o J Z l s b d h g : Nat) : F :=
  both (requestCodeF I z o J l s b d h g)
    (both (availableF w Z s) (both (.mem b w) (both (.mem d w) (both (mapsF h d w) (mapsF g d w)))))

theorem liveRequestS (env : Nat → V) (w I z o J Z l s b d h g : Nat) :
    sat (liveRequestF w I z o J Z l s b d h g) env ↔
      LiveRequest (env w) (env I) (env z) (env o) (env J) (env Z) (env l) (env s) (env b) (env d) (env h) (env g) := by
  simp only [liveRequestF,LiveRequest,andS,requestCodeS,availableS,sat,mapsS]

def MeetsRequest (w I z o N i j Z s b d h g x : V) : Prop :=
  ∃ m, m ∈ w ∧ row Z s m ∧ m ∉ b ∧ Written w I z o N i j m d h g x

def meetsRequestF (w I z o N i j Z s b d h g x : Nat) : F :=
  ex (both (.mem 0 (w+1)) (both (rowF (Z+1) (s+1) 0) (both (.imp (.mem 0 (b+1)) .bot)
    (writtenF (w+1) (I+1) (z+1) (o+1) (N+1) (i+1) (j+1) 0 (d+1) (h+1) (g+1) (x+1)))))

theorem meetsRequestS (env : Nat → V) (w I z o N i j Z s b d h g x : Nat) :
    sat (meetsRequestF w I z o N i j Z s b d h g x) env ↔
      MeetsRequest (env w) (env I) (env z) (env o) (env N) (env i) (env j) (env Z) (env s) (env b) (env d) (env h) (env g) (env x) := by
  simp only [meetsRequestF,MeetsRequest,exS,andS,sat,rowS,Not,writtenS,push]

def IncidentTest (w I z o N i j J Z l x : V) : Prop :=
  ∀ s b d h g, LiveRequest w I z o J Z l s b d h g → MeetsRequest w I z o N i j Z s b d h g x

def incidentTestF (w I z o N i j J Z l x : Nat) : F :=
  .all (.all (.all (.all (.all (.imp (liveRequestF (w+5) (I+5) (z+5) (o+5) (J+5) (Z+5) (l+5) 4 3 2 1 0)
    (meetsRequestF (w+5) (I+5) (z+5) (o+5) (N+5) (i+5) (j+5) (Z+5) 4 3 2 1 0 (x+5)))))))

theorem incidentTestS (env : Nat → V) (w I z o N i j J Z l x : Nat) :
    sat (incidentTestF w I z o N i j J Z l x) env ↔
      IncidentTest (env w) (env I) (env z) (env o) (env N) (env i) (env j) (env J) (env Z) (env l) (env x) := by
  simp only [incidentTestF,IncidentTest,sat,liveRequestS,meetsRequestS,push]

def IncidentSet (w I z o N i j J Z l U : V) : Prop :=
  ∀ x, x ∈ U ↔ maps x w w ∧ IncidentTest w I z o N i j J Z l x

def incidentSetF (w I z o N i j J Z l U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (both (mapsF 0 (w+1) (w+1))
    (incidentTestF (w+1) (I+1) (z+1) (o+1) (N+1) (i+1) (j+1) (J+1) (Z+1) (l+1) 0)))

theorem incidentSetS (env : Nat → V) (w I z o N i j J Z l U : Nat) :
    sat (incidentSetF w I z o N i j J Z l U) env ↔
      IncidentSet (env w) (env I) (env z) (env o) (env N) (env i) (env j) (env J) (env Z) (env l) (env U) := by
  simp only [incidentSetF,IncidentSet,sat,iffS,andS,mapsS,incidentTestS,push]

theorem incidentRequirement (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ne : i ≠ j) (index : inj J)
    (read : IncidentSet w I z o N i j J Z l U) : RealOpen w U ∧ RealDense w U := by
  by_cases live : ∃ s b d h g, LiveRequest w I z o J Z l s b d h g
  · obtain ⟨s,b,d,h,g,live⟩ := live
    have rule (x : V) (gx : maps x w w) (ok : MeetsRequest w I z o N i j Z s b d h g x) :
        x ∈ U := by
      refine (read x).mpr ⟨gx,?_⟩
      intro s' b' d' h' g' t'
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := live.1.unique num index t'.1
      exact ok
    obtain ⟨_,av,bw,dw,gh,gg⟩ := show LiveRequest w I z o J Z l s b d h g from live
    constructor
    · intro x xu
      obtain ⟨m,mw,sel,mb,wr⟩ := ((read x).mp xu).2 s b d h g live
      obtain ⟨k,kw,open'⟩ := wr.openAt H hw num bank dw
      exact ⟨k,kw,fun y gy eq => rule y gy ⟨m,mw,sel,mb,open' y eq⟩⟩
    intro x k gx kw
    obtain ⟨t,tw,bd⟩ := slotBound H hw num bank kw
    obtain ⟨r,rw,br,tr⟩ := jointLength H hw bw tw
    obtain ⟨m,mw,sel,mr⟩ := av r rw
    have fresh : ∀ l n, l ∈ k → ¬ IncidentSlot w I z o N i j m n l := by
      intro l n lk pos
      exact mr (tr m (pos.elim (fun p' => (bd _ _ _ _ lk p').1) (fun p' => (bd _ _ _ _ lk p').2)))
    obtain ⟨y,gy,eq,wr⟩ := writeFresh H num bank ne gh gg gx fresh
    exact ⟨y,gy,eq,rule y gy ⟨m,mw,sel,fun mb => mr (br m mb),wr⟩⟩
  have all' (x : V) (gx : maps x w w) : x ∈ U :=
    (read x).mpr ⟨gx,fun s b d h g act => (live ⟨s,b,d,h,g,act⟩).elim⟩
  obtain ⟨z',zw,_⟩ := hw.1.1
  exact ⟨fun _ _ => ⟨z',zw,fun y gy _ => all' y gy⟩,
    fun x k gx _ => ⟨x,gx,SameWord.refl x k,all' x gx⟩⟩

end IU4102.Native
