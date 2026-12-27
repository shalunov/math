import IU4102KeepWindow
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

def HoldsOn (w x k : V) (pred : V → Prop) : Prop :=
  ∃ D, RealTests w D ∧ ∀ y, maps y w w → SameWord x y k → Passes w D y → pred y

theorem HoldsOn.narrow {pred : V → Prop} (test : HoldsOn w x k pred)
    (pre : SameWord x y k) (le' : sub k l) : HoldsOn w y l pred := by
  obtain ⟨T,gT,read⟩ := test
  exact ⟨T,gT,fun r gr word => read r gr (pre.trans (word.cut le'))⟩

theorem HoldsOn.combine (H : ZF V) (hw : omega w) {p q : V → Prop}
    (l : HoldsOn w x k p) (r' : HoldsOn w x k q) :
    HoldsOn w x k (fun y => p y ∧ q y) := by
  obtain ⟨T,gT,lt⟩ := l
  obtain ⟨S,gS,rt⟩ := r'
  obtain ⟨D,gD,pass⟩ := intersectTests H hw gT gS
  exact ⟨D,gD,fun y gy word ok =>
    ⟨lt y gy word ((pass y).mp ok).1,rt y gy word ((pass y).mp ok).2⟩⟩

theorem HoldsOn.realize (H : ZF V) (hw : omega w) (ad : AD w) {pred : V → Prop}
    (test : HoldsOn w x k pred) (gx : maps x w w) (kw : k ∈ w) :
    ∃ y, maps y w w ∧ SameWord x y k ∧ pred y := by
  obtain ⟨T,gT,read⟩ := test
  obtain ⟨y,gy,word,ok⟩ := passInWord H hw ad gT gx kw
  exact ⟨y,gy,word,read y gy word ok⟩

theorem wordDecision (H : ZF V) (hw : omega w) (ad : AD w)
    (gx : maps x w w) (kw : k ∈ w) (A : V) :
    ∃ y l, maps y w w ∧ l ∈ w ∧ SameWord x y k ∧ sub k l ∧
      (HoldsOn w y l (fun u => u ∈ A) ∨ HoldsOn w y l (fun u => u ∉ A)) := by
  obtain ⟨p,op,inside,pr⟩ := wordCylinder H hw gx kw
  obtain ⟨X,rX⟩ := graphSpace H w w
  obtain ⟨B,read⟩ := sep H X (fun u => ∃ v, val p u v ∧ v ∈ A)
    (ex (both (valF 2 1 0) (.mem 0 3))) (push p fun _ => A)
    (by intro; simp only [exS,andS,valS,sat,push])
  obtain ⟨s,i,D,gs,iw,tests,decision⟩ := localObserverDecision H hw ad B
  obtain ⟨y,sy⟩ := total op.fn gs
  obtain ⟨l,lw,kl,il⟩ := jointLength H hw kw iw
  obtain ⟨q',oq,_,qr⟩ := wordCylinder H hw gs lw
  obtain ⟨T,gT,back⟩ := doubleTests H hw tests oq oq
  have ret (u : V) (gu : maps u w w) (word : SameWord y u l) (ok : Passes w T u) :
      ∃ v, maps v w w ∧ SameWord s v i ∧ Passes w D v ∧ (v ∈ B ↔ u ∈ A) := by
    obtain ⟨v,uv⟩ := total oq.fn gu
    have fix := ((qr u v).mp uv).2
    have gv := (typed oq.fn uv).2
    have vu : val p v u := by
      refine (pr v u).mpr ⟨gv,gu,?_⟩
      intro n b
      by_cases nk : n ∈ k
      · have eq := (inside s y sy n b nk).trans (word n b (kl n nk))
        exact ⟨fun nv => .inl ⟨nk,eq.mpr nv⟩,
          fun h' => eq.mp (h'.resolve_right fun t' => t'.1 nk).2⟩
      have eq : val v n b ↔ val u n b := by
        by_cases nl : n ∈ l
        · exact (fix.head n b nl).symm.trans
            ((((pr s y).mp sy).2.tail nk b).symm.trans (word n b nl))
        exact fix.tail nl b
      exact ⟨fun nv => .inr ⟨nk,eq.mpr nv⟩,
        fun h' => eq.mp (h'.resolve_left fun t' => nk t'.1).2⟩
    refine ⟨v,gv,fix.head.cut il,(back u v v uv uv ok).1,(read v).trans
      ⟨?_,fun ua => ⟨(rX v).mpr gv,u,vu,ua⟩⟩⟩
    rintro ⟨_,t,vt,ta⟩
    exact (unique op.fn vt vu) ▸ ta
  refine ⟨y,l,(typed op.fn sy).2,lw,inside s y sy,kl,?_⟩
  rcases decision with pos|neg
  · left
    refine ⟨T,gT,?_⟩
    intro u gu word ok
    obtain ⟨v,gv,sv,pass,iff'⟩ := ret u gu word ok
    exact iff'.mp (pos v gv sv pass)
  right
  refine ⟨T,gT,?_⟩
  intro u gu word ok
  obtain ⟨v,gv,sv,pass,iff'⟩ := ret u gu word ok
  exact fun ua => neg v gv sv pass (iff'.mpr ua)


end IU4102.Native
