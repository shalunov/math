import IU4102MiddleGrid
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

structure WingLabels (w c₀ c₁ f g h : V) : Prop where
  labels : maps h w w
  inject : inj h
  common : ∀ m n, SharedIndex c₀ c₁ m n → ∀ b, val h m b ↔ val f n b
  read : ∀ m b, val h m b → (∃ n, SharedIndex c₀ c₁ m n ∧ val f n b) ∨
    ((¬ ∃ r, val c₀ r m) ∧ val g m b)

theorem wingLabels (H : ZF V) (left : SharedLabels w a L W k c₀ priv₀)
    (mid : SharedLabels w a L W k c₁ True)
    (gf : maps f w w) (gg : maps g w w) (fi : inj f) (gi : inj g) (apart : ApartRows f g) :
    ∃ h, WingLabels w c₀ c₁ f g h := by
  obtain ⟨u,gu,ru⟩ := payloadCompose H mid.labels gf
  obtain ⟨h,gh,rh⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (MergeValue c₀ u g) (mergeValueF 2 3 4 1 0) (push c₀ (push u fun _ => g))
    (by intros; simp only [mergeValueS,push])
    (by
      intro m mw
      by_cases hc : ∃ b, val c₀ b m
      · obtain ⟨b,bm⟩ := hc
        obtain ⟨x,bx⟩ := total gu (typed left.labels bm).1
        refine ⟨x,(typed gu bx).2,fun t' => ⟨?_,fun e' => .inl ⟨b,bm,e'.symm ▸ bx⟩⟩⟩
        rintro (⟨d,dm,dt⟩|⟨no,_⟩)
        · exact unique gu ((left.single d b m dm bm) ▸ dt) bx
        exact (no ⟨b,bm⟩).elim
      obtain ⟨x,mx⟩ := total gg mw
      refine ⟨x,(typed gg mx).2,fun t' => ⟨?_,fun e' => .inr ⟨hc,e'.symm ▸ mx⟩⟩⟩
      rintro (⟨b,bm,_⟩|⟨_,mt⟩)
      · exact (hc ⟨b,bm⟩).elim
      exact unique gg mt mx)
  have read (m b : V) (mb : val h m b) :
      (∃ n, SharedIndex c₀ c₁ m n ∧ val f n b) ∨ ((¬ ∃ r, val c₀ r m) ∧ val g m b) := by
    rcases ((rh m b).mp mb).2 with ⟨l,lm,lb⟩|priv
    · obtain ⟨n,ln,nb⟩ := (ru l b).mp lb
      exact .inl ⟨n,⟨l,lm,ln⟩,nb⟩
    exact .inr priv
  refine ⟨h,gh,?_,?_,read⟩
  · intro m l b mb lb
    rcases read m b mb with ⟨n,⟨s,sm,sn⟩,nb⟩|⟨_,gb⟩ <;>
      rcases read l b lb with ⟨t',⟨r',rl,rt⟩,tb⟩|⟨_,gl⟩
    · have nt := fi n t' b nb tb
      subst t'
      exact unique left.labels sm ((mid.single r' s n rt sn) ▸ rl)
    · exact (apart n l b nb gl).elim
    · exact (apart t' m b tb gb).elim
    · exact gi m l b gb gl
  · rintro m n ⟨d,dm,dn⟩ b
    refine ⟨?_,fun nb => (rh m b).mpr ⟨(typed left.labels dm).2,
      .inl ⟨d,dm,(ru d b).mpr ⟨n,dn,nb⟩⟩⟩⟩
    intro mb
    obtain ⟨r',rm,rb⟩ := (((rh m b).mp mb).2.resolve_right fun h' => h'.1 ⟨d,dm⟩)
    obtain ⟨l,dl,lb⟩ := (ru d b).mp ((left.single r' d m rm dm) ▸ rb)
    exact (unique mid.labels dl dn) ▸ lb

theorem WingLabels.exact (wing : WingLabels w c₀ c₁ f g h)
    (fi : inj f) (apart : ApartRows f g) (mb : val h m b) (nd : val f n d) :
    b = d ↔ SharedIndex c₀ c₁ m n := by
  constructor
  · rintro rfl
    rcases wing.read m b mb with ⟨l,ml,lb⟩|⟨_,gb⟩
    · exact (fi l n b lb nd) ▸ ml
    exact (apart n m b nd gb).elim
  intro mn
  exact unique wing.labels mb ((wing.common m n mn d).mpr nd)

theorem WingLabels.apart (l : WingLabels w c₀ c₁ f g₀ h₀)
    (r' : WingLabels w c₂ c₃ f g₁ h₁)
    (colours : ThreeInjections w f g₀ g₁) (disj : ApartRows c₁ c₃) : ApartRows h₀ h₁ := by
  intro m n b mb nb
  rcases l.read m b mb with ⟨i,⟨u',_,ui⟩,ib⟩|⟨_,gb⟩ <;>
    rcases r'.read n b nb with ⟨j,⟨v',_,vj⟩,jb⟩|⟨_,hb⟩
  · exact disj u' v' i ui ((colours.i₀ j i b jb ib) ▸ vj)
  · exact colours.sep₀₂ i n b ib hb
  · exact colours.sep₀₁ j m b jb gb
  · exact colours.sep₁₂ m n b gb hb


end IU4102.Native
