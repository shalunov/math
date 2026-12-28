import IU4102SwapClassPoint
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W i j k p m n b d x y z f g σ τ q p₀ p₁ q₀ q₁ r s m' n' b' d' : V}
variable {mult mult₀ mult₁ local₀ local₁ : Prop}

section
omit [Membership V V]

theorem Exchange.deterministic (h : Exchange b d x y) (g : Exchange b d x z) : y = z := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨u,v,rfl⟩
  · rcases g with ⟨_,rfl⟩|⟨rfl,rfl⟩|⟨bad,_⟩
    · rfl
    · rfl
    exact (bad rfl).elim
  · rcases g with ⟨rfl,rfl⟩|⟨_,rfl⟩|⟨_,bad,_⟩
    · rfl
    · rfl
    exact (bad rfl).elim
  exact (((g.resolve_left fun k => u k.1).resolve_left fun k => v k.1).2.2).symm

theorem Exchange.same (h : Exchange b d x y) (g : Exchange b d r s) : x = r ↔ y = s :=
  ⟨fun e => h.deterministic (e.symm ▸ g),fun e => h.rev.deterministic (e.symm ▸ g.rev)⟩

theorem Exchange.diagonal (h : Exchange b b x y) : x = y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,rfl⟩ <;> rfl

theorem Exchange.equalLabel (b x : V) : Exchange b b x x := by
  by_cases h : x = b
  · exact .inl ⟨h,h⟩
  exact .inr (.inr ⟨h,h,rfl⟩)

end

/-- Involutive lift of a class transposition. If the two classes coincide,
only the designated members are exchanged. -/
structure ClassSwap (w a L W i p m n b d σ : V) : Prop where
  labels : maps p w w
  per : SlotPermutation w σ
  sib : ∀ x y, val σ x y → Siblings w a L W i x y
  move : val σ m n
  rev : ∀ x y, val σ x y → val σ y x
  fixed : ∀ x y, val σ x y → ¬ val p x b → ¬ val p x d → x = y
  single : b = d → ∀ x y, val σ x y → Exchange m n x y
  lift : ∀ x y r s, val σ x y → val p x r → val p y s → Exchange b d r s

theorem ClassSwap.back (sw : ClassSwap w a L W i p m n b d σ) : val σ n m :=
  sw.rev _ _ sw.move

theorem ClassSwap.codes (sw : ClassSwap w a L W i p m n b d σ)
    (xy : val σ x y) (rs : Exchange b d r s) : val p x r ↔ val p y s := by
  constructor
  · intro xr
    obtain ⟨t,yt⟩ := total sw.labels (typed sw.per.1 xy).2
    exact (sw.lift _ _ _ _ xy xr yt).deterministic rs ▸ yt
  intro ys
  obtain ⟨t,xt⟩ := total sw.labels (typed sw.per.1 xy).1
  exact (sw.lift _ _ _ _ xy xt ys).rev.deterministic rs.rev ▸ xt

theorem ClassSwap.group (sw : ClassSwap w a L W i p m n b d σ) :
    RowRespects σ σ (InGroup p) (InGroup p) := by
  have step {x y r s : V} (xy : val σ x y) (rs : val σ r s) :
      InGroup p x r → InGroup p y s := by
    rintro ⟨t,xt,rt⟩
    obtain ⟨u,yu⟩ := total sw.labels (typed sw.per.1 xy).2
    exact ⟨u,yu,(sw.codes rs (sw.lift _ _ _ _ xy xt yu)).mp rt⟩
  exact fun _ _ _ _ xy rs => ⟨step xy rs,step (sw.rev _ _ xy) (sw.rev _ _ rs)⟩

#print axioms ClassSwap.codes
#print axioms ClassSwap.group

end IU4102.Native
