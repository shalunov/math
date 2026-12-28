import IU4102SlotMixture
import IU4102CoordinateProjection
import IU4102IncidentBits
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N L W e X p k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ d S b B
  S₀ S₁ D E Y A T Z U U₀ U₁ D₀ D₁ E₀ E₁ Y₀ Y₁ r m n x : V}
variable {priv₀ priv₁ local₀ local₁ : Prop}

/-- The mask contains every visible slot and every slot paired with a visible one. -/
theorem closedSlotMask (H : ZF V) (hw : omega w) (bw : b ∈ w)
    (left : SharedLabels w a L W k c₃ priv₀) (right : SharedLabels w a L W k c₀ priv₁) :
    ∃ S B, B ∈ w ∧ sub b S ∧ sub S B ∧
      ∀ m, m ∈ S ↔ m ∈ b ∨ ∃ n, n ∈ b ∧ SharedIndex c₃ c₀ m n := by
  obtain ⟨d,dw,bound⟩ := reverseBound H hw right.labels right.single bw
  obtain ⟨l,lw,cap⟩ := forwardBound H hw left.labels dw
  obtain ⟨B,Bw,bB,lB⟩ := jointLength H hw bw lw
  let P := fun m => m ∈ b ∨ ∃ n, n ∈ b ∧ SharedIndex c₃ c₀ m n
  have inside (m : V) (h : P m) : m ∈ B := by
    rcases h with mb|⟨n,nb,s,sm,sn⟩
    · exact bB _ mb
    exact lB _ (cap s m (bound s n sn nb) sm)
  obtain ⟨S,read⟩ := sep H B P (alt (.mem 0 1)
    (ex (both (.mem 0 2) (sharedIndexF 3 4 1 0)))) (push b (push c₃ fun _ => c₀))
    (by intro; simp only [P,orS,sat,exS,andS,sharedIndexS,push])
  have exact' (m : V) := (read m).trans ⟨And.right,fun h => ⟨inside m h,h⟩⟩
  exact ⟨S,B,Bw,fun m mb => (exact' m).mpr (.inl mb),fun m ms => ((read m).mp ms).1,exact'⟩

theorem matchedMasks (H : ZF V) (hw : omega w) (bw : b ∈ w)
    (left : SharedLabels w a L W k c₃ priv₀) (right : SharedLabels w a L W k c₀ priv₁) :
    ∃ B S₀ S₁, B ∈ w ∧ sub b S₀ ∧ sub b S₁ ∧ sub S₀ B ∧ sub S₁ B ∧
      ∀ m n, SharedIndex c₃ c₀ m n → (m ∈ S₀ ↔ n ∈ S₁) := by
  obtain ⟨S₀,A,aw,b₀,s₀,r₀⟩ := closedSlotMask H hw bw left right
  obtain ⟨S₁,C,cw,b₁,s₁,r₁⟩ := closedSlotMask H hw bw right left
  obtain ⟨B,Bw,aB,cB⟩ := jointLength H hw aw cw
  refine ⟨B,S₀,S₁,Bw,b₀,b₁,fun m h => aB m (s₀ m h),fun n h => cB n (s₁ n h),?_⟩
  rintro m n ⟨x,xm,xn⟩
  rw [r₀,r₁]
  constructor
  · rintro (mb|⟨t,tb,y,ym,yt⟩)
    · exact .inr ⟨m,mb,x,xn,xm⟩
    have eq := left.single y x m ym xm
    subst y
    exact .inl (unique right.labels yt xn ▸ tb)
  rintro (nb|⟨t,tb,y,yn,yt⟩)
  · exact .inr ⟨n,nb,x,xm,xn⟩
  have eq := right.single y x n yn xn
  subst y
  exact .inl (unique left.labels yt xm ▸ tb)

theorem SlotMixture.typedPair (H : ZF V) (ha : ord a)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (left : SlotMixture w a I z o N d k i j S₀ b D₀ E₀ Y₀)
    (right : SlotMixture w a I z o N d k i j S₁ b D₁ E₁ Y₁)
    (agree : ∀ m n, SharedIndex c₃ c₀ m n → (m ∈ S₀ ↔ n ∈ S₁))
    (src : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₁)
    (tgt : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ E₀ E₁) :
    TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y₀ Y₁ := by
  obtain ⟨below,cells,c₀',c₁',cross,e₀',e₁'⟩ := src
  obtain ⟨below',cells',c₀'',c₁'',cross',e₀'',e₁''⟩ := tgt
  have ne {x y : V} (xy : x ∈ y) : x ≠ y := by intro eq; subst y; exact noSelfMem H x xy
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro r rk
    have ra := ha.1 _ ka r rk
    have ri := (ki r).mpr (.inl rk)
    have rj := (ij r).mpr (.inl ri)
    apply rawByCells H left.raw right.raw ra
    intro m x _ h
    apply (right.cells r m x ra (ne ri) (ne rj)).mpr
    refine (Mix.congr ?_ (relReplace (below r rk) m x) (relReplace (below' r rk) m x)).mp
      ((left.cells r m x ra (ne ri) (ne rj)).mp h)
    simp [ChosenSlot,ne rk]
  · intro m n sh x
    have nk := ne (succMem ki)
    have nj := ne ((ij k).mpr (.inl (succMem ki)))
    rw [left.cells _ _ _ ka nk nj,right.cells _ _ _ ka nk nj]
    exact Mix.congr (by simp [ChosenSlot,agree m n sh]) (cells m n sh x) (cells' m n sh x)
  · intro m n l group' sh
    rw [left.first,left.first]
    exact Mix.congr Iff.rfl (c₀' m n l group' sh) (c₀'' m n l group' sh)
  · intro m n l group' sh
    rw [right.first,right.first]
    exact Mix.congr Iff.rfl (c₁' m n l group' sh) (c₁'' m n l group' sh)
  · intro m n l t paired sh
    rw [left.first,right.first]
    exact Mix.congr (agree l t sh) (cross m n l t paired sh) (cross' m n l t paired sh)
  · intro m n l group' paired
    rw [left.second,left.second]
    exact Mix.congr Iff.rfl (e₀' m n l group' paired) (e₀'' m n l group' paired)
  intro m n l group' paired
  rw [right.second,right.second]
  exact Mix.congr Iff.rfl (e₁' m n l group' paired) (e₁'' m n l group' paired)

#print axioms matchedMasks
#print axioms SlotMixture.typedPair
end IU4102.Native
