import IU4102FibreRequirement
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


def RichFibre (w p A D : V) : Prop :=
  ∀ i y k h, i ∈ w → val p y D → k ∈ w → past y k h → ∃ r, val p r D ∧ sub h r ∧ row A i r

theorem PhysicalChart.richDiagrams (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ad : AD w) (tests : RealTests w A) :
    ∃ T, DiagramTests w I z o N X T ∧ ∀ D, Passes w T D → RichFibre w p A D := by
  obtain ⟨J,gJ,ij⟩ := historyIndex H hw ad
  obtain ⟨T,gT,eT⟩ := codedGraph (A := el w)
    (T := fun U => sub U X ∧ DiagramOpen w I z o N X U ∧ DiagramDense w I z o N X U) H
    ⟨w,fun _ => Iff.rfl⟩ (FibreSet w I z o J p A X) (fibreSetF 2 3 4 5 6 7 8 9 1 0)
    (push w (push I (push z (push o (push J (push p (push A (fun _ => X)))))))) (by intros; simp only [fibreSetS,push])
    (by
      intro n nw
      obtain ⟨U,rU⟩ := sep H X (IndexedFibre w I z o J p A n)
        (indexedFibreF 1 2 3 4 5 6 7 8 0) (push w (push I (push z (push o (push J (push p (push A (fun _ => n))))))))
        (by intro; simp only [indexedFibreS,push])
      have read : FibreSet w I z o J p A X n U := rU
      refine ⟨U,⟨fun D du => ((rU D).mp du).1,?_⟩,
        fun V' => ⟨fun h => ext H fun D => (h D).trans (rU D).symm,fun eq => eq.symm ▸ read⟩⟩
      by_cases ran : ∃ i h, FiberIndex w I z o J n i h
      · obtain ⟨i,h,j,nij,hj,y,k,gy,kw,hy⟩ := ran
        have pack {D : V} (dx : D ∈ X) (req : FibreRequirement p A i h D) : D ∈ U := by
          refine (rU D).mpr ⟨dx,?_⟩
          rintro i' h' ⟨j',nij',hj',_⟩
          obtain ⟨rfl,rfl⟩ := num.unique n i j i' j' nij nij'
          exact (ij h h' j hj hj') ▸ req
        constructor
        · intro D du
          obtain ⟨dx,req⟩ := (rU D).mp du
          obtain ⟨l,lw,op⟩ := chart.reqOpen H hw num bank tests kw hy dx
            (req i h ⟨j,nij,hj,y,k,gy,kw,hy⟩)
          exact ⟨l,lw,fun v vx near => pack vx (op v vx near)⟩
        intro D l dx lw
        obtain ⟨i',j',iw,_,nij'⟩ := num.decode n nw
        have iw' := (num.unique n i' j' i j nij' nij).1 ▸ iw
        obtain ⟨v,vx,ne,req⟩ := chart.reqDense H hw num bank tests iw' kw hy dx lw
        exact ⟨v,vx,ne,pack vx req⟩
      have all' {D : V} (dx : D ∈ X) : D ∈ U :=
        (rU D).mpr ⟨dx,fun i h ind => (ran ⟨i,h,ind⟩).elim⟩
      refine ⟨fun _ _ => ⟨n,nw,fun _ vx _ => all' vx⟩,?_⟩
      intro D k dx _
      obtain ⟨x,xd⟩ := chart.onto H hw num bank D dx
      exact ⟨D,dx,(chart.openCylinder H hw num bank xd dx k).mpr ⟨x,xd,.refl _ _⟩,all' dx⟩)
  refine ⟨T,gT,?_⟩
  intro D pass i y k h iw yd kw hy
  have gy := (typed chart.fn yd).1
  obtain ⟨j,hj⟩ := total gJ (show history w h from
    ⟨k,kw,pastMaps gy ((omegaOrd H hw).1 k kw) hy⟩)
  obtain ⟨n,nw,nij⟩ := num.encode i j iw (typed gJ hj).2
  obtain ⟨U,nU,du⟩ := pass n nw
  exact ((((eT n U).mp nU).2 D).mp du).2 i h ⟨j,nij,hj,y,k,gy,kw,hy⟩ ⟨y,yd,pastSub hy⟩

end IU4102.Native
