import IU4102ReadRows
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

theorem DiagramMove.digitPrefix (H : ZF V) (hw : omega w)
    (x' : DiagramMove w a L W U D T) (y' : DiagramMove w a L W U D' T₁)
    (kl : rel U i k l) (dig : void i ∨ lim i) (dw : d ∈ w)
    (kp : rel D i k p) (lq : rel T i l q)
    (kx : rel D' i k x) (ly : rel T₁ i l y)
    (old : SameWord p x d) : SameWord q y d := by
  have one {x y : V} (cell : MovedCell w L W U i x y) (zi : void i) : y = x := by
    rcases cell with ⟨_,eq⟩|⟨j,ji,_⟩|⟨li,_⟩
    · exact eq
    · exact (zi j (succMem ji)).elim
    · exact (li.1 zi).elim
  have other {x y : V} (cell : MovedCell w L W U i x y) (li : lim i) :
      MovedPath w L W U i x y := by
    rcases cell with ⟨zi,_⟩|⟨j,ji,_⟩|⟨_,path⟩
    · exact (li.1 zi).elim
    · exact (li.2 ⟨j,ji⟩).elim
    · exact path
  have u' := x'.cell kl kp lq
  have v' := y'.cell kl kx ly
  rcases dig with zi|li
  · rw [one u' zi,one v' zi]
    exact old
  exact (other u' li).isometry H (other v' li) (ordMember (omegaOrd H hw) dw) old

theorem actionFiniteRead (H : ZF V) (hw : omega w) (ha : ord a)
    (obs : RawObservations w a X O I N z₀ i₁ i₂ i₃) (gr : graph r (el X) (el X))
    (act : ∀ x y, val r x y → DiagramMove w a L W U x y) : FiniteRead w O r := by
  intro x y b xy bw by'
  obtain ⟨dx,_⟩ := typed gr xy
  have mv := act x y xy
  obtain ⟨bset,vs,ys⟩ := by'
  rcases ((obs.read b bset).mp vs).2 with ⟨i,l,n,m,c,read⟩|⟨_,all⟩
  · obtain ⟨f,q,yf,fl,ly⟩ := ((read y).mp ys).2
    have ia := (typed mv.target.family yf).1
    obtain ⟨k,kl⟩ := mv.per.ontoAt ia (typed (mv.target.roster yf) fl).1
    have kw := (mv.per.types kl).2.1
    have lq : rel y i l q := ⟨f,yf,fl⟩
    rcases ly with ⟨digit,nm⟩|⟨⟨j,ji⟩,nq⟩
    · obtain ⟨p,kp⟩ := mv.source.cellAt ia kw
      have nw := (typed (mv.target.digitMap H hw digit lq) nm).1
      obtain ⟨d,dw,nd⟩ := hw.1.2 n nw
      obtain ⟨h,hh,pass,force⟩ :=
        obs.follow H hw dx mv.source digit (mv.source.digitMap H hw digit kp) kp dw
      refine ⟨h,hh,pass,?_⟩
      intro x' y' v' test
      have next := act x' y' v'
      obtain ⟨u,ku⟩ := next.source.cellAt ia kw
      obtain ⟨v,g,yg,lv⟩ := next.target.cellAt ia (mv.per.types kl).2.2
      have same := mv.digitPrefix H hw next kl digit dw kp lq ku ⟨g,yg,lv⟩
        (force x' u (typed gr v').1 next.source ku test)
      exact (obs.coordinate bw c (typed gr v').2).mpr
        ⟨g,v,yg,lv,.inl ⟨digit,(same n m (succMem nd)).mp nm⟩⟩
    · have nw := (typed (mv.target.successor i j f yf ji) fl).2 n nq
      obtain ⟨z,zn⟩ := mv.per.ontoAt (ha.1 i ia j (succMem ji)) nw
      have edge := (mv.link H ji kl zn).mpr ⟨q,lq,nq⟩
      obtain ⟨h,hh,pass,force⟩ := obs.edge H hw dx mv.source ji edge
      refine ⟨h,hh,pass,?_⟩
      intro x' y' v' test
      have next := act x' y' v'
      obtain ⟨v,⟨g,yg,lv⟩,nv⟩ :=
        (next.link H ji kl zn).mp (force x' (typed gr v').1 next.source test)
      exact (obs.coordinate bw c (typed gr v').2).mpr ⟨g,v,yg,lv,.inr ⟨⟨j,ji⟩,nv⟩⟩
  · obtain ⟨z,zw,zz⟩ := hw.1.1
    obtain ⟨h,gh,_⟩ := constantGraph (A := el z) (B := el w) H ⟨z,fun _ => Iff.rfl⟩ zw
    exact ⟨h,⟨z,zw,gh⟩,fun n _ nj => (zz n (typed gh nj).1).elim,
      fun _ _ uv _ => ⟨bset,vs,all.symm ▸ (typed gr uv).2⟩⟩


end IU4102.Native
