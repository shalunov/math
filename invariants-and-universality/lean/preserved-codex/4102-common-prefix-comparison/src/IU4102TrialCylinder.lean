import IU4102TrialCategory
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

def FixedHead (w x k y t : V) : Prop :=
  maps t w w ∧ ∀ n v, val t n v ↔ ((n ∈ k ∧ val x n v) ∨ (n ∉ k ∧ val y n v))

def fixedHeadF (w x k y t : Nat) : F :=
  both (mapsF t w w) (.all (.all (iffF (valF (t+2) 1 0)
    (alt (both (.mem 1 (k+2)) (valF (x+2) 1 0))
      (both (.imp (.mem 1 (k+2)) .bot) (valF (y+2) 1 0))))))

theorem fixedHeadS (s : Nat → V) (w x k y t : Nat) :
    sat (fixedHeadF w x k y t) s ↔
      FixedHead (s w) (s x) (s k) (s y) (s t) := by
  simp only [fixedHeadF,FixedHead,andS,mapsS,sat,iffS,orS,valS,Not,push]

theorem fixedHead (H : ZF V) (gx : maps x w w) (k : V) (gy : maps y w w) :
    ∃ t, maps t w w ∧ ∀ b, FixedHead w x k y b ↔ b = t := by
  obtain ⟨t,gt,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (fun n v => (n ∈ k ∧ val x n v) ∨ (n ∉ k ∧ val y n v))
    (alt (both (.mem 1 2) (valF 3 1 0)) (both (.imp (.mem 1 2) .bot) (valF 4 1 0)))
    (push k (push x fun _ => y)) (by intros; simp only [orS,andS,sat,valS,Not,push])
    (by
      intro n nw
      by_cases nk : n ∈ k
      · obtain ⟨v,nv⟩ := total gx nw
        refine ⟨v,(typed gx nv).2,fun b => ⟨?_,fun e => .inl ⟨nk,e.symm ▸ nv⟩⟩⟩
        exact fun test => unique gx (test.resolve_right fun f' => f'.1 nk).2 nv
      obtain ⟨v,nv⟩ := total gy nw
      refine ⟨v,(typed gy nv).2,fun b => ⟨?_,fun e => .inr ⟨nk,e.symm ▸ nv⟩⟩⟩
      exact fun test => unique gy (test.resolve_left fun f' => nk f'.1).2 nv)
  have spec : FixedHead w x k y t := by
    refine ⟨gt,fun n v => (read n v).trans (and_iff_right_of_imp ?_)⟩
    exact fun test => test.elim (fun b => (typed gx b.2).1) (fun b => (typed gy b.2).1)
  exact ⟨t,gt,fun b => ⟨fun h' =>
    graphValUnique H h'.1 gt fun n v => (h'.2 n v).trans (spec.2 n v).symm,fun e => e.symm ▸ spec⟩⟩

theorem FixedHead.head (p' : FixedHead w x k y t) : SameWord x t k :=
  fun n v nk => ⟨fun nv => (p'.2 n v).mpr (.inl ⟨nk,nv⟩),
    fun nt => (((p'.2 n v).mp nt).resolve_right fun b => b.1 nk).2⟩

theorem FixedHead.tail (p' : FixedHead w x k y t) (nk : n ∉ k) (v : V) :
    val t n v ↔ val y n v := (p'.2 n v).trans
  ⟨fun h' => (h'.resolve_left fun b => nk b.1).2, fun nv => .inr ⟨nk,nv⟩⟩

theorem wordCylinder (H : ZF V) (hw : omega w) (gx : maps x w w) (kw : k ∈ w) :
    ∃ g, OpenParam w g ∧ InsideWord g x k ∧
      ∀ y t, val g y t ↔ maps y w w ∧ FixedHead w x k y t := by
  obtain ⟨g,gg,read⟩ := codedGraph (A := RealStream w) (T := RealStream w) H
    (graphSpace H w w) (FixedHead w x k) (fixedHeadF 2 3 4 1 0)
    (push w (push x fun _ => k)) (by intros; simp only [fixedHeadS,push])
    (fun _ gy => fixedHead H gx k gy)
  refine ⟨g,⟨gg,?_,?_⟩,fun y t yt => ((read y t).mp yt).2.head,read⟩
  · intro y t j yt jw
    have first := ((read y t).mp yt).2
    refine ⟨j,jw,?_⟩
    intro b c bc pre n v nj
    have second := ((read b c).mp bc).2
    by_cases nk : n ∈ k
    · exact (first.head n v nk).symm.trans (second.head n v nk)
    exact (first.tail nk v).trans ((pre n v nj).trans (second.tail nk v).symm)
  · intro y t j yt jw
    obtain ⟨d,dw,kd,jd⟩ := jointLength H hw kw jw
    obtain ⟨gy,first⟩ := (read y t).mp yt
    refine ⟨d,dw,?_⟩
    intro c gc pre
    obtain ⟨b,gb,eq⟩ := fixedHead H gy j gc
    have second := (eq b).mpr rfl
    refine ⟨b,(read b c).mpr ⟨gb,gc,?_⟩,second.head⟩
    intro n v
    by_cases nk : n ∈ k
    · have eq' := (first.head n v nk).trans (pre n v (kd n nk))
      exact ⟨fun nv => .inl ⟨nk,eq'.mpr nv⟩,
        fun h' => eq'.mp (h'.resolve_right fun e' => e'.1 nk).2⟩
    have eq' : val c n v ↔ val b n v := by
      by_cases nj : n ∈ j
      · exact (pre n v (jd n nj)).symm.trans ((first.tail nk v).trans (second.head n v nj))
      exact (second.tail nj v).symm
    exact ⟨fun nv => .inr ⟨nk,eq'.mp nv⟩,
      fun h' => eq'.mpr (h'.resolve_left fun e' => nk e'.1).2⟩


end IU4102.Native
