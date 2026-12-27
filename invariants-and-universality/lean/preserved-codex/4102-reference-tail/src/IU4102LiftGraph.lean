import IU4102WordControl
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


theorem StreamMotion.localDigit (H : ZF V) (per : TreeAction w a L W U) (trees : AddressTrees w a L W)
    (ia : i ∈ a) (gx : maps x w w) (mv : StreamMotion w L W U i x y) (nw : n ∈ w) :
    ∃ d, d ∈ w ∧ ∀ x' y', maps x' w w → StreamMotion w L W U i x' y' →
      SameWord x x' d → ∀ v, val y n v ↔ val y' n v := by
  have hw := trees.nats
  obtain ⟨s,sw,ns⟩ := hw.1.2 n nw
  rcases mv with ⟨gy,⟨zi,rfl⟩|⟨j,ji,row'⟩|⟨li,path⟩⟩
  · refine ⟨s,sw,?_⟩
    rintro x' y' _ ⟨_,⟨_,rfl⟩|⟨j,ji,_⟩|⟨li,_⟩⟩
    · exact fun word v => word n v (succMem ns)
    · exact (zi j (succMem ji)).elim
    exact (li.1 zi).elim
  · obtain ⟨m,mn⟩ := per.ontoAt (trees.height.1 i ia j (succMem ji)) nw
    obtain ⟨d,dw,md⟩ := hw.1.2 m (per.types mn).2.1
    refine ⟨d,dw,?_⟩
    rintro x' y' _ ⟨_,⟨zi,_⟩|⟨j',ji',row''⟩|⟨li,_⟩⟩
    · exact (zi j (succMem ji)).elim
    · have eq := predEq H ji' ji
      subst j'
      exact fun word v => (row' m n v mn).symm.trans
        ((word m v (succMem md)).trans (row'' m n v mn))
    exact (li.2 ⟨j,ji⟩).elim
  obtain ⟨r,_,_,_,read,eq⟩ := per.pathHomeomorphism H trees ia li
  have xy := (read x y gx gy).mpr ((per.pathExact H trees ia li gx gy).mp path)
  refine ⟨s,sw,?_⟩
  rintro x' y' gx' ⟨gy',⟨zi,_⟩|⟨j,ji,_⟩|⟨_,path'⟩⟩
  · exact (li.1 zi).elim
  · exact (li.2 ⟨j,ji⟩).elim
  have xy' := (read x' y' gx' gy').mpr ((per.pathExact H trees ia li gx' gy').mp path')
  exact fun word v => (eq x y x' y' s xy xy' sw).mp word n v (succMem ns)

structure LiftGraph (w I z o N L W U g : V) : Prop where
  fn : graph g (RealStream w) (RealStream w)
  read : ∀ x y, val g x y ↔ maps x w w ∧ CodeMotion w I z o N L W U x y

theorem liftGraph (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (per : TreeAction w a L W U) (trees : AddressTrees w a L W) :
    ∃ g, LiftGraph w I z o N L W U g := by
  obtain ⟨g,gg,read⟩ := codedGraph (A := RealStream w) (T := RealStream w) H
    (graphSpace H w w) (CodeMotion w I z o N L W U) (codeMotionF 2 3 4 5 6 7 8 9 1 0)
    (push w (push I (push z (push o (push N (push L (push W (fun _ => U)))))))) (by intros; simp only [codeMotionS,push])
    (fun _ gx => codeMotion H num bank per trees gx)
  exact ⟨g,gg,read⟩

theorem LiftGraph.localDigit (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (per : TreeAction w a L W U) (trees : AddressTrees w a L W)
    (lift' : LiftGraph w I z o N L W U g) (xy : val g x y) (jw : j ∈ w) :
    ∃ d, d ∈ w ∧ ∀ s t, val g s t → SameWord x s d → ∀ v, val y j v ↔ val t j v := by
  have hw := trees.nats
  obtain ⟨gx,mv⟩ := (lift'.read x y).mp xy
  by_cases occ : Occupied w I z o N j
  · obtain ⟨i,l,n,pos⟩ := occ
    obtain ⟨_,ia,lw,nw⟩ := pos.extent bank
    obtain ⟨d,ld⟩ := bank.slot ia lw
    obtain ⟨m,ml⟩ := per.ontoAt ia lw
    obtain ⟨b,mb⟩ := bank.slot ia (per.types ml).2.1
    have bw := (bank.typeOf mb).2.2
    obtain ⟨p,gp,ep⟩ := trialStream H hw num gx bw
    obtain ⟨q,_,eq⟩ := per.streamMotion H trees ia gp
    have step := (eq q).mpr rfl
    have sp := (ep p).mpr rfl
    have sq := mv.readColumn H num bank per trees gx ld ⟨m,b,p,ml,mb,sp,step⟩
    obtain ⟨k,kw,ctrl⟩ := step.localDigit H per trees ia gp nw
    obtain ⟨r,rw,control⟩ := trialContinuous H hw num bw sp kw
    refine ⟨r,rw,?_⟩
    intro s t st word v
    obtain ⟨gs,mv'⟩ := (lift'.read s t).mp st
    obtain ⟨p',gp',ep'⟩ := trialStream H hw num gs bw
    obtain ⟨q',_,eq'⟩ := per.streamMotion H trees ia gp'
    have step' := (eq' q').mpr rfl
    have sp' := (ep' p').mpr rfl
    have sq' := mv'.readColumn H num bank per trees gs ld ⟨m,b,p',ml,mb,sp',step'⟩
    have hit (u f : V) (h' : TrialStream w I z o u d f) : val f n v ↔ val u j v :=
      (h'.2 n v).trans ((and_iff_right nw).trans (pos.digit H hw num bank ld u v))
    exact (hit y q sq).symm.trans
      ((ctrl p' q' gp' step' (control s p' gs sp' word) v).trans (hit t q' sq'))
  obtain ⟨d,dw,jd⟩ := hw.1.2 j jw
  exact ⟨d,dw,fun s t st word v => (mv.idle jw occ v).trans
    ((word j v (succMem jd)).trans ((((lift'.read s t).mp st).2.idle jw occ v).symm))⟩


end IU4102.Native
