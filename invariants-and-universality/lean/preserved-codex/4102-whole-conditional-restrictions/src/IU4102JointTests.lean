import IU4102JointSection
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

variable {P' : V}

structure TailTest (w u v S h g D A : V) : Prop where
  first : maps h w w
  second : maps g w w
  tests : RealTests w A
  read : ∀ n r, n ∈ w → maps r w w → (row A n r ↔ Sectioned w u v S h g D n r)

set_option maxHeartbeats 800000 in
theorem StreamProduct.tailTest (H : ZF V) (hw : omega w) (ad : AD w)
    (prod : StreamProduct w u v) (tests : RealTests w D) (S : V) :
    ∃ h g A, TailTest w u v S h g D A := by
  obtain ⟨P,gp,rich⟩ := prod.pairedSections H hw ad S tests
  obtain ⟨p,pp,pass⟩ := passRealTests H hw ad gp
  obtain ⟨h,ph⟩ := total prod.fst pp
  obtain ⟨g,pg⟩ := total prod.snd pp
  have gh := (typed prod.fst ph).2
  have gg := (typed prod.snd pg).2
  obtain ⟨T,gt,section'⟩ := rich _ _ _ ph pg pass
  obtain ⟨R,space⟩ := graphSpace H w w
  obtain ⟨A,ga,read⟩ := codedGraph (A := el w)
    (T := fun U => (∀ r, r ∈ U → maps r w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (fun n B => ∀ r, r ∈ B ↔ maps r w w ∧ Sectioned w u v S h g D n r)
    (.all (iffF (.mem 0 1) (both (mapsF 0 3 3) (sectionedF 3 4 5 6 7 8 9 2 0))))
    (push w (push u (push v (push S (push h (push g fun _ => D))))))
    (by intros; simp only [sat,iffS,andS,mapsS,sectionedS,push]) (by
      intro n nw
      obtain ⟨B,rb⟩ := sep H R (Sectioned w u v S h g D n)
        (sectionedF 1 2 3 4 5 6 7 8 0)
        (push w (push u (push v (push S (push h (push g (push D fun _ => n)))))))
        (by intro; simp only [sectionedS,push])
      have eq (r : V) : r ∈ B ↔ maps r w w ∧ Sectioned w u v S h g D n r :=
        (rb r).trans (and_congr (space r) Iff.rfl)
      refine ⟨B,⟨fun _ x => ((eq _).mp x).1,?_,?_⟩,fun B' => ⟨fun e' =>
        ext H fun r => (e' r).trans (eq r).symm,fun e' => e'.symm ▸ eq⟩⟩
      · intro r br
        obtain ⟨_,t,pt,C,nc,tc⟩ := (eq r).mp br
        obtain ⟨d,dw,ok⟩ := (typed tests nc).2.2.1 _ tc
        refine ⟨d,dw,?_⟩
        intro s gs sr
        obtain ⟨q,pq⟩ := PatchPair.arbitrary H prod gh gg gs S
        obtain ⟨_,_,_,_,_,_,qu,_⟩ := show PatchPair w u v S h g s q from id pq
        exact (eq s).mpr ⟨gs,q,pq,C,nc,ok q (typed prod.fst qu).1 (pt.common prod pq dw sr)⟩
      intro r d gr dw
      obtain ⟨s,gs,same,ps⟩ := passInWord H hw ad gt gr dw
      obtain ⟨x,sx⟩ := total prod.fst gs
      obtain ⟨y,sy⟩ := total prod.snd gs
      obtain ⟨t,l,m,tl,tm,fl,fm,pd⟩ := section' _ _ _ sx sy ps
      exact ⟨s,gs,same,(eq _).mpr ⟨gs,t,⟨x,y,l,m,sx,sy,tl,tm,fl,fm⟩,pd _ nw⟩⟩)
  refine ⟨h,g,A,gh,gg,ga,?_⟩
  intro n r nw gr
  obtain ⟨C,nc⟩ := total ga nw
  constructor
  · rintro ⟨B,nb,rb⟩
    exact ((((read _ _).mp nb).2 _).mp rb).2
  exact fun hit => ⟨C,nc,(((read _ _).mp nc).2 r).mpr ⟨gr,hit⟩⟩

theorem TailTest.complete (H : ZF V) (hw : omega w) (prod : StreamProduct w u v)
    (test : TailTest w u v S h g D A) (gr : maps r w w) (pass : Passes w A r) :
    ∃ t, PatchPair w u v S h g r t ∧ Passes w D t := by
  obtain ⟨t,rt⟩ := PatchPair.arbitrary H prod test.first test.second gr S
  refine ⟨t,rt,?_⟩
  intro n nw
  obtain ⟨t',rt',hit⟩ := (test.read _ _ nw gr).mp (pass _ nw)
  exact rt'.uniqueOutput H hw prod rt ▸ hit

end IU4102.Native
