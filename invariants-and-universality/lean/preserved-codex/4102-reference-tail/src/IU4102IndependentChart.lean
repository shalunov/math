import IU4102Splicer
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


structure IndependentChart (w X p u v S g p₀ p₁ : V) : Prop where
  splice : Splicer w u v S g
  graphs : RawChart w X p₀ p₁
  fst : ∀ r D, val p₀ r D ↔ ∃ x, val u r x ∧ val p x D
  snd : ∀ r D, val p₁ r D ↔ ∃ x, val g r x ∧ val p x D

theorem independentChart (H : ZF V) (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v) (S : V) :
    ∃ g p₀ p₁, IndependentChart w X p u v S g p₀ p₁ := by
  obtain ⟨g,mix⟩ := splicer H prod S
  obtain ⟨p₀,g₀,e₀⟩ := chain H prod.fst chart.fn
  obtain ⟨p₁,g₁,e₁⟩ := chain H mix.openMap.fn chart.fn
  exact ⟨g,p₀,p₁,mix,⟨g₀,g₁⟩,e₀,e₁⟩

theorem IndependentChart.coverage (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S g p₀ p₁) (ka : sub k a) (D T : V) :
    (∃ r, val p₀ r D ∧ val p₁ r T) ↔ D ∈ X ∧ T ∈ X ∧ RawBelow D T k := by
  have prod := pair'.splice.product
  constructor
  · rintro ⟨r,rd,rt⟩
    obtain ⟨x,rx,xd⟩ := (pair'.fst r D).mp rd
    obtain ⟨y,ry,yt⟩ := (pair'.snd r T).mp rt
    obtain ⟨l,rl⟩ := total prod.snd (typed prod.fst rx).1
    obtain ⟨b,lb⟩ := total chart.fn (typed prod.snd rl).2
    exact ⟨(typed chart.fn xd).2,(typed chart.fn yt).2,
      (chart.splice H hw num bank mask ka xd lb yt ((pair'.splice.atPair rx rl).mp ry)).1⟩
  rintro ⟨dx,tx,pre⟩
  obtain ⟨x,xd⟩ := chart.onto H hw num bank D dx
  obtain ⟨y,yt⟩ := chart.onto H hw num bank T tx
  obtain ⟨r,rx,ry⟩ := prod.pair x y (typed chart.fn xd).1 (typed chart.fn yt).1
  obtain ⟨l,rl⟩ := total pair'.splice.openMap.fn (typed prod.fst rx).1
  obtain ⟨b,lb⟩ := total chart.fn (typed pair'.splice.openMap.fn rl).2
  obtain ⟨left,right⟩ := chart.splice H hw num bank mask ka xd yt lb ((pair'.splice.atPair rx ry).mp rl)
  have rb := (chart.space b).mp (typed chart.fn lb).2
  have rt := (chart.space T).mp tx
  have eq : T = b := by
    apply graphValUnique H rt.family rb.family
    intro i f
    by_cases ik : i ∈ k
    · exact (pre i ik f).symm.trans (left i ik f)
    by_cases ia : i ∈ a
    · exact right i ia ik f
    exact iff_of_false (fun v' => ia (typed rt.family v').1) (fun v' => ia (typed rb.family v').1)
  exact ⟨r,(pair'.fst r D).mpr ⟨x,rx,xd⟩,(pair'.snd r T).mpr ⟨l,rl,eq.symm ▸ lb⟩⟩

def PairHit (t f p₀ p₁ r : V) : Prop :=
  ∃ D T, val p₀ r D ∧ val p₁ r T ∧ Observed t f D T

def pairHitF (t f p₀ p₁ r : Nat) : F :=
  ex (ex (both (valF (p₀+2) (r+2) 1) (both (valF (p₁+2) (r+2) 0) (observedF (t+2) (f+2) 1 0))))

theorem pairHitS (s : Nat → V) (t f p₀ p₁ r : Nat) :
    sat (pairHitF t f p₀ p₁ r) s ↔
      PairHit (s t) (s f) (s p₀) (s p₁) (s r) := by
  simp only [pairHitF,PairHit,exS,andS,valS,observedS,push]

theorem hitSet (H : ZF V) (w t f p₀ p₁ : V) :
    ∃ D : V, ∀ r, r ∈ D ↔ maps r w w ∧ PairHit t f p₀ p₁ r := by
  obtain ⟨S,read⟩ := graphSpace H w w
  obtain ⟨D,e⟩ := sep H S (PairHit t f p₀ p₁) (pairHitF 1 2 3 4 0)
    (push t (push f (push p₀ fun _ => p₁))) (by intro; simp only [pairHitS,push])
  exact ⟨D,fun r => (e r).trans (and_congr (read r) Iff.rfl)⟩

theorem PairHit.read (ch : RawChart w X p₀ p₁)
    (hit : PairHit t f p₀ p₁ r) (rd : val p₀ r D) (rt : val p₁ r T) :
    Observed t f D T := by
  obtain ⟨D',T',rd',rt',ok⟩ := hit
  exact (unique ch.1 rd' rd) ▸ (unique ch.2 rt' rt) ▸ ok


end IU4102.Native
