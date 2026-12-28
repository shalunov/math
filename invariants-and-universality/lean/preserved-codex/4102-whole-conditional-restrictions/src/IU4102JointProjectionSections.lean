import IU4102JointProjectionDemand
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

theorem OpenParam.relativeDense (H : ZF V) (hw : omega w)
    (op : OpenParam w p) (tests : RealTests w D) (hy : past y k h) (kw : k ∈ w)
    (iw : i ∈ w) (gx : maps x w w) (lw : l ∈ w) :
    ∃ t, maps t w w ∧ SameWord x t l ∧ (Accessible w p h t → InFibreHit p D i h t) := by
  by_cases yes : Accessible w p h x
  · obtain ⟨r,z,rz,hr,xz⟩ := yes _ lw
    obtain ⟨m,mw,close⟩ := op.continuous _ _ _ rz lw
    obtain ⟨d,dw,md,kd⟩ := jointLength H hw mw kw
    obtain ⟨A,ia⟩ := total tests iw
    obtain ⟨s,gs,rs,sa⟩ := (typed tests ia).2.2.2 r d (typed op.fn rz).1 dw
    obtain ⟨t,st⟩ := total op.fn gs
    exact ⟨t,(typed op.fn st).2,xz.trans (close s t st (rs.cut md)),fun _ =>
      ⟨s,st,subStep H hy hr (rs.cut kd),A,ia,sa⟩⟩
  exact ⟨x,gx,.refl _ _,fun h => (yes h).elim⟩

set_option maxHeartbeats 1600000 in
theorem OpenParam.fibreRequests (H : ZF V) (hw : omega w) (ad : AD w)
    (op : OpenParam w p) (tests : RealTests w D) :
    ∃ T, RealTests w T ∧ ∀ x, Passes w T x →
      ∀ i y k h, i ∈ w → maps y w w → k ∈ w → past y k h →
        Accessible w p h x → InFibreHit p D i h x := by
  obtain ⟨J,gJ,ij⟩ := historyIndex H hw ad
  obtain ⟨I,z,o,pn⟩ := pairNumberingExists H hw ad
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨T,gT,eT⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (fun n U => ∀ x, x ∈ U ↔ FibreRequest w I z o J p D n x)
    (.all (iffF (.mem 0 1) (fibreRequestF 3 4 5 6 7 8 9 2 0)))
    (push w (push I (push z (push o (push J (push p fun _ => D))))))
    (by intros; simp only [sat,iffS,fibreRequestS,push]) (by
      intro n nw
      obtain ⟨U,e⟩ := sep H X (FibreRequest w I z o J p D n)
        (fibreRequestF 1 2 3 4 5 6 7 8 0)
        (push w (push I (push z (push o (push J (push p (push D fun _ => n)))))))
        (by intro; simp only [fibreRequestS,push])
      have read : ∀ x, x ∈ U ↔ FibreRequest w I z o J p D n x :=
        fun x => (e x).trans (and_iff_right_of_imp fun pr => (hX x).mpr pr.1)
      refine ⟨U,⟨fun x xu => ((read x).mp xu).1,?_⟩,
        fun V' => ⟨fun h => ext H fun x => (h x).trans (read x).symm,fun eq => eq.symm ▸ read⟩⟩
      by_cases ran : ∃ i h, FiberIndex w I z o J n i h
      · obtain ⟨i,h,j,ix,hj,y,k,gy,kw,hy⟩ := ran
        have pack {x : V} (gx : maps x w w) (hit : Accessible w p h x → InFibreHit p D i h x) :
            x ∈ U := by
          apply (read x).mpr
          refine ⟨gx,?_⟩
          rintro i' h' ⟨j',ix',hj',_⟩
          obtain ⟨rfl,rfl⟩ := pn.unique _ _ _ _ _ ix ix'
          exact (ij _ _ _ hj hj') ▸ hit
        constructor
        · intro x xu
          obtain ⟨l,lw,get⟩ := op.relativeOpen H hw tests hy kw
            (((read x).mp xu).2 i h ⟨j,ix,hj,y,k,gy,kw,hy⟩)
          exact ⟨l,lw,fun v gv eq => pack gv (get v gv eq)⟩
        intro x l gx lw
        obtain ⟨i',j',iw,_,ix'⟩ := pn.decode n nw
        have iw' := (pn.unique _ _ _ _ _ ix' ix).1 ▸ iw
        obtain ⟨v,gv,eq,hit⟩ := op.relativeDense H hw tests hy kw iw' gx lw
        exact ⟨v,gv,eq,pack gv hit⟩
      have all {x : V} (gx : maps x w w) : x ∈ U :=
        (read x).mpr ⟨gx,fun i h ind => (ran ⟨i,h,ind⟩).elim⟩
      exact ⟨fun _ _ => ⟨n,nw,fun _ gv _ => all gv⟩,fun x k gx _ => ⟨x,gx,.refl _ _,all gx⟩⟩)
  refine ⟨T,gT,?_⟩
  intro x pass i y k h iw gy kw hy
  obtain ⟨j,hj⟩ := total gJ (show history w h from
    ⟨k,kw,pastMaps gy ((omegaOrd H hw).1 k kw) hy⟩)
  obtain ⟨n,nw,ix⟩ := pn.encode i j iw (typed gJ hj).2
  obtain ⟨U,nU,xU⟩ := pass n nw
  exact ((((eT n U).mp nU).2 x).mp xU).2 i h ⟨j,ix,hj,y,k,gy,kw,hy⟩

end IU4102.Native
