import IU4102ThreeCharts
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

theorem FixedDiagram.initialTriple (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (ka : k ∈ a)
    (ki : succ k i) (ij : succ i j) (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) :
    ∃ D, TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D D D := by
  obtain ⟨D₀,J₀,dx,dj,good⟩ := data.toFixedBank.goodPoint H hw ha lad tw
  have raw := (data.raw D₀).mp dx
  obtain ⟨b,bw,_⟩ := hw.1.1
  obtain ⟨f,df⟩ := total raw.family ka
  obtain ⟨v,bv⟩ := total (raw.roster df) bw
  obtain ⟨S,gs,read⟩ := constantGraph (A := el w) (B := CellShape w k) H
    ⟨w,fun _ => Iff.rfl⟩ (typed (raw.roster df) bv).2
  obtain ⟨D,rd,pre,ds,si,sj,_⟩ := installSplit H hw ka ki ij raw gs
  have xx := (data.raw D).mpr rd
  obtain ⟨J,bj⟩ := total data.family xx
  have old : ReadDiagrams w a L W P A G K M C E Q X B D₀ D J₀ J :=
    ⟨data.toFixedBank,hw,ha,lad,tw,dj,bj⟩
  have pair {r s p t u e m n : V} {priv : Prop}
      (l : SharedLabels w a L W k r priv) (r' : SharedLabels w a L W k s True) :
      TypedPair k i j r s p t u e m n D D := by
    refine ⟨fun _ _ _ => Iff.rfl,?_,fun x y z _ _ => iff_of_false (si x z) (si y z),
      fun x y z _ _ => iff_of_false (si x z) (si y z),
      fun x y z d _ _ => iff_of_false (si x z) (si y d),
      fun x y z _ _ => iff_of_false (sj x z) (sj y z),
      fun x y z _ _ => iff_of_false (sj x z) (sj y z)⟩
    rintro x y ⟨b,bx,by'⟩ z
    exact (rd.readCell ds).trans ((read x z).trans
      ((and_congr (iff_of_true (typed l.labels bx).2 (typed r'.labels by').2) Iff.rfl).trans
        ((read y z).symm.trans (rd.readCell ds).symm)))
  exact ⟨D,xx,xx,xx,pair pat.out₀.common pat.parts.left,pair pat.out₁.common pat.parts.right,
    J,bj,fun m mk r mr => good m r ((old.commonRead H ka pre m mk r).mpr mr)⟩


end IU4102.Native
