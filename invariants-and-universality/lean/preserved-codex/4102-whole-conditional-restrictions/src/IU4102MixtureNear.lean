import IU4102MixtureTyped
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N L W e X p k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ d S b B
  S₀ S₁ D E Y A T Z U U₀ U₁ D₀ D₁ E₀ E₁ Y₀ Y₁ r m n x : V}
variable {priv₀ priv₁ local₀ local₁ : Prop}

/-- Visible columns at inactive ranks must be disjoint from their
images. At the two predecessor ranks we instead displace the bounded
sets of slot numbers. No condition at rank j is needed. -/
structure WindowDisplacement (w I z o N d k i j B U : V) : Prop where
  inactive : ∀ r m l q n t s, r ≠ k → r ≠ i → r ≠ j → rel U r m l →
    CellPosition w I z o N q r m n → CellPosition w I z o N t r l s → t ∈ d → q ∉ d
  split : ∀ m l, rel U k m l → m ∈ B → l ∉ B
  next : ∀ m l, rel U i m l → m ∈ B → l ∉ B

theorem SlotMixture.near (bank : ColumnBank w a I z o e N)
    (ki : succ k i) (ij : succ i j) (rd : RawAddressData w a D)
    (mix : SlotMixture w a I z o N d k i j S b D E Y)
    (bd : ∀ q r m n, q ∈ d → CellPosition w I z o N q r m n → m ∈ b ∧ n ∈ b)
    (bs : sub b S) : Near w I z o N d D Y := by
  intro q r m n x y qd pos mx my
  obtain ⟨mb,nb⟩ := bd q r m n qd pos
  by_cases ri : r = i
  · subst r
    exact rd.digitOfLink ki mix.raw mx my
      ((mix.first m n).trans (Mix.left (bs _ nb))).symm
  by_cases rj : r = j
  · subst r
    exact rd.digitOfLink ij mix.raw mx my
      ((mix.second m n).trans (Mix.left nb)).symm
  have chosen : ChosenSlot w I z o N d k S r m := by
    by_cases rk : r = k
    · exact .inl ⟨rk,bs _ mb⟩
    exact .inr ⟨rk,q,n,qd,pos⟩
  have yx := (mix.cells r m x (pos.extent bank).2.1 ri rj).mpr (.inl ⟨chosen,mx⟩)
  cases mix.raw.cellUnique yx my
  exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

theorem SlotMixture.movedNear (H : ZF V) (trees : AddressTrees w a L W)
    (bank : ColumnBank w a I z o e N) (ki : succ k i) (ij : succ i j)
    (mix : SlotMixture w a I z o N d k i j S b D E Y)
    (bd : ∀ q r m n, q ∈ d → CellPosition w I z o N q r m n → m ∈ b ∧ n ∈ b)
    (bs : sub b S) (sb : sub S B) (far : WindowDisplacement w I z o N d k i j B U)
    (u : DiagramMove w a L W U E T) (v : DiagramMove w a L W U Y Z) :
    Near w I z o N d T Z := by
  intro q r m n x y qd pos mx my
  obtain ⟨mb,nb⟩ := bd q r m n qd pos
  obtain ⟨_,ra,mw,nw⟩ := pos.extent bank
  obtain ⟨m',pm⟩ := u.per.ontoAt ra mw
  by_cases ri : r = i
  · subst r
    obtain ⟨n',pn⟩ := u.per.ontoAt (trees.height.1 i ra k (succMem ki)) nw
    have out : n' ∉ S := fun h => far.split _ _ pn (sb _ h) (sb _ (bs _ nb))
    exact u.target.digitOfLink ki v.target mx my ((u.link H ki pm pn).symm.trans
      (((mix.first _ _).trans (Mix.right out)).symm.trans (v.link H ki pm pn)))
  by_cases rj : r = j
  · subst r
    obtain ⟨n',pn⟩ := u.per.ontoAt (trees.height.1 j ra i (succMem ij)) nw
    have out : n' ∉ b := fun h => far.next _ _ pn (sb _ (bs _ h)) (sb _ (bs _ nb))
    exact u.target.digitOfLink ij v.target mx my ((u.link H ij pm pn).symm.trans
      (((mix.second _ _).trans (Mix.right out)).symm.trans (v.link H ij pm pn)))
  have outside : ¬ ChosenSlot w I z o N d k S r m' := by
    rintro (⟨rfl,h⟩|⟨rk,q',n',qd',pos'⟩)
    · exact far.split _ _ pm (sb _ h) (sb _ (bs _ mb))
    exact far.inactive _ _ _ _ _ _ _ rk ri rj pm pos' pos qd qd'
  obtain ⟨x',h⟩ := u.source.cellAt ra (u.per.types pm).2.1
  have hy := (mix.cells r m' x' ra ri rj).mpr (.inr ⟨outside,h⟩)
  cases u.coincide H trees v (fun _ _ _ _ => Iff.rfl) pm pm h hy mx my
  exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

#print axioms SlotMixture.near
#print axioms SlotMixture.movedNear
end IU4102.Native
