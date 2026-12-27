import IU4102MatchCluster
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


theorem TapeCluster.action (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (gx : maps x w w) (gy : maps y w w) (cl : TapeCluster w a L W N x y) :
    ∃ U, TreeAction w a L W U ∧ ∀ i m n, rel U i m n ↔ SlotAt N x i m n := by
  obtain ⟨U,gu,read⟩ := codedGraph (A := el a) (T := SlotPermutation w) H ⟨a,fun _ => Iff.rfl⟩
    (TapeRow w N x) (tapeRowF 2 3 4 1 0) (push w (push N fun _ => x))
    (by intros; simp only [tapeRowS,push]) (by
      intro i ia
      obtain ⟨f,gf,ef⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
        (SlotAt N x i) (slotAtF 2 3 4 1 0) (push N (push x fun _ => i))
        (by intros; simp only [slotAtS,push]) (by
          intro m mw
          obtain ⟨b,mb⟩ := bank.slot ia mw
          obtain ⟨n,bn⟩ := total gx (bank.typeOf mb).2.2
          have mn : SlotAt N x i m n := ⟨b,mb,bn⟩
          exact ⟨n,(typed gx bn).2,fun l => ⟨fun ml => ml.functional bank gx mn,fun eq => eq.symm ▸ mn⟩⟩)
      have e : ∀ m n, val f m n ↔ SlotAt N x i m n := by
        intro m n
        refine (ef m n).trans (and_iff_right_of_imp ?_)
        rintro ⟨b,mb,_⟩
        exact (bank.typeOf mb).2.1
      refine ⟨f,⟨gf,?_,?_⟩,fun σ => ⟨fun h => graphValUnique H h.1 gf fun m n =>
        (h.2 m n).trans (e m n).symm,fun eq => eq.symm ▸ (show TapeRow w N x i f from ⟨gf,e⟩)⟩⟩
      · intro m l n mn ln
        obtain ⟨_,act,v,z'⟩ := cl.joint H hw num bank ((e _ _).mp mn) ((e _ _).mp ln)
        exact act.distinct v z'
      intro n nw
      obtain ⟨m,mn⟩ := cl.onto H hw num bank gy ia nw
      exact ⟨m,(e _ _).mpr mn⟩)
  have law : ∀ i m n, rel U i m n ↔ SlotAt N x i m n := by
    intro i m n
    constructor
    · rintro ⟨f,if',mn⟩
      exact (((read _ _).mp if').2.2 _ _).mp mn
    rintro ⟨b,mb,bn⟩
    obtain ⟨f,if'⟩ := total gu (bank.typeOf mb).1
    exact ⟨f,if',(((read _ _).mp if').2.2 _ _).mpr ⟨b,mb,bn⟩⟩
  refine ⟨U,⟨⟨gu⟩,?_⟩,law⟩
  intro i j m n k l mn kl
  obtain ⟨_,act,p,q⟩ := cl.joint H hw num bank ((law _ _ _).mp mn) ((law _ _ _).mp kl)
  exact act.parent _ _ _ _ _ _ p q

theorem boundedMarking (H : ZF V) (bank : ColumnBank w a I z o e N) (d : V) :
    ∃ S, ∀ i m, row S i m ↔ ∃ b, rel N i m b ∧ b ∈ d := by
  obtain ⟨S,gs,ev⟩ := codedGraph (A := el a) (T := fun _ => True) H ⟨a,fun _ => Iff.rfl⟩
    (fun i R => ∀ m, m ∈ R ↔ ∃ b, rel N i m b ∧ b ∈ d)
    (.all (iffF (.mem 0 1) (ex (both (relF 4 3 1 0) (.mem 0 5)))))
    (push N (fun _ => d)) (by intros; simp only [sat,iffS,exS,andS,relS,push]) (by
      intro i _
      obtain ⟨R,read⟩ := sep H w (fun m => ∃ b, rel N i m b ∧ b ∈ d)
        (ex (both (relF 2 3 1 0) (.mem 0 4))) (push N (push i (fun _ => d)))
        (by intros; simp only [sat,exS,andS,relS,push])
      have good : ∀ m, m ∈ R ↔ ∃ b, rel N i m b ∧ b ∈ d := by
        intro m
        refine (read m).trans (and_iff_right_of_imp ?_)
        rintro ⟨_,mb,_⟩
        exact (bank.typeOf mb).2.1
      exact ⟨R,True.intro,fun T => ⟨fun test => ext H fun m =>
        (test m).trans (good m).symm,fun eq => eq.symm ▸ good⟩⟩)
  refine ⟨S,?_⟩
  intro i m
  constructor
  · rintro ⟨R,iR,mr⟩
    exact (((ev _ _).mp iR).2 m).mp mr
  rintro ⟨b,mb,bd⟩
  obtain ⟨R,iR⟩ := total gs (bank.typeOf mb).1
  exact ⟨R,iR,(((ev _ _).mp iR).2 m).mpr ⟨b,mb,bd⟩⟩


end IU4102.Native
