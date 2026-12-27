import IU4102PairInstall
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {priv₀ priv₁ local₀ local₁ : Prop}

theorem realizePayloads (H : ZF V) (hw : omega w) (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (raw₀ : RawAddressData w a D) (raw₁ : RawAddressData w a D') (below : RawBelow D D' k)
    (gf : TypedRoster w k f) (gg : TypedRoster w k g) (gh : TypedRoster w k h) :
    ∃ x y S T, RawAddressData w a x ∧ RawAddressData w a y ∧
      TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ x y ∧
      RawBelow D x k ∧ RawBelow D' y k ∧ val x k S ∧ val y k T ∧
      MergedRow w k c₀ f g S ∧ MergedRow w k c₁ f h T ∧
      ∀ b, b ≠ k → b ≠ i → b ≠ j → ∀ l, (val D b l ↔ val x b l) ∧ (val D' b l ↔ val y b l) := by
  obtain ⟨S,s⟩ := left.common.merge H gf gg
  obtain ⟨T,t⟩ := right.common.merge H gf gh
  obtain ⟨x,rx,bx,xs,xi,xj,ex'⟩ := installSplit H hw ka ki ij raw₀ s.entries
  obtain ⟨y,ry,by',yt,yi,yj,ey⟩ := installSplit H hw ka ki ij raw₁ t.entries
  refine ⟨x,y,S,T,rx,ry,?_,bx,by',xs,yt,s,t,fun b r d e l =>
    ⟨ex' b r d e l,ey b r d e l⟩⟩
  refine ⟨fun b bk l => (bx b bk l).symm.trans ((below b bk l).trans (by' b bk l)),?_,
    fun m n l _ _ => iff_of_false (xi m l) (xi n l),
    fun m n l _ _ => iff_of_false (yi m l) (yi n l),
    fun m n l r _ _ => iff_of_false (xi m l) (yi n r),
    fun m n l _ _ => iff_of_false (xj m l) (xj n l),
    fun m n l _ _ => iff_of_false (yj m l) (yj n l)⟩
  rintro m n ⟨b,bm,bn⟩ z
  exact (rx.readCell xs).trans ((s.commonRead left.common bm).trans
    ((t.commonRead right.common bn).symm.trans (ry.readCell yt).symm))

theorem limitPayloadRange (H : ZF V) (hw : omega w) (ka : k ∈ a) (ki : succ k i)
    (ij : succ i j) (lk : lim k)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (raw₀ : RawAddressData w a D) (raw₁ : RawAddressData w a D') (below : RawBelow D D' k)
    (gf : graph f (el w) (RealStream w)) (gg : graph g (el w) (RealStream w))
    (gh : graph h (el w) (RealStream w)) :
    ∃ x y, RawAddressData w a x ∧ RawAddressData w a y ∧
      TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ x y ∧
      RawBelow D x k ∧ RawBelow D' y k ∧
      (∀ m n p, val c₀ m n → (rel x k n p ↔ val f m p)) ∧
      (∀ m n p, val c₁ m n → (rel y k n p ↔ val f m p)) ∧
      (∀ n p, n ∈ w → (¬ ∃ m, val c₀ m n) → (rel x k n p ↔ val g n p)) ∧
      (∀ n p, n ∈ w → (¬ ∃ m, val c₁ m n) → (rel y k n p ↔ val h n p)) ∧
      ∀ b, b ≠ k → b ≠ i → b ≠ j → ∀ l, (val D b l ↔ val x b l) ∧ (val D' b l ↔ val y b l) := by
  have typedPath {v : V} (gv : graph v (el w) (RealStream w)) : TypedRoster w k v :=
    retype gv fun _ _ e => ⟨fun z => (lk.1 z).elim,fun j jk => (lk.2 ⟨j,jk⟩).elim,
      fun _ => (typed gv e).2⟩
  obtain ⟨x,y,S,T,rx,ry,pair',bx,by',xs,yt,s,t,kept⟩ :=
    realizePayloads H hw ka ki ij left right raw₀ raw₁ below (typedPath gf) (typedPath gg) (typedPath gh)
  refine ⟨x,y,rx,ry,pair',bx,by',fun _ _ _ mn =>
    (rx.readCell xs).trans (s.commonRead left.common mn),
    fun _ _ _ mn => (ry.readCell yt).trans (t.commonRead right.common mn),?_,?_,kept⟩
  · intro n p nw no
    refine (rx.readCell xs).trans ((s.read n p).trans ⟨?_,fun np => ⟨nw,.inr ⟨no,np⟩⟩⟩)
    rintro ⟨_,⟨m,mn,_⟩|⟨_,np⟩⟩
    · exact (no ⟨m,mn⟩).elim
    · exact np
  · intro n p nw no
    refine (ry.readCell yt).trans ((t.read n p).trans ⟨?_,fun np => ⟨nw,.inr ⟨no,np⟩⟩⟩)
    rintro ⟨_,⟨m,mn,_⟩|⟨_,np⟩⟩
    · exact (no ⟨m,mn⟩).elim
    · exact np


end IU4102.Native
