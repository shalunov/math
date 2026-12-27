import IU4102FreeChild
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D' : V}

theorem ReadPair.plain (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {b i F₀ F₁ : V} (_bi : val f b i) (_jf : val J i F₀) (jf' : val J' i F₁)
    (ni : ¬ ∃ j, succ j i) (nb : ¬ ∃ c, succ c b)
    (test : ∀ k l x y, val F₀ k x → val F₁ l y →
      (rel E i x y → LetterEq E' X I Y I' b k l) ∧
      (rel E' d t t' → LetterEq E' X I Y I' b k l → rel E i x y)) :
    LetterLink w a L W E S E' d z t t' X I Y I' b i F₀ F₁ := by
  have no : ¬ ∃ l n, AddressIndex a L i l n := by
    rintro ⟨l,n,_,nr⟩
    exact ni (tripleRankIsSucc H p.nats p.zero.2 (p.triple l n i nr))
  constructor
  · intro k l r s x y rk sl rx sy eq
    have er := (freeSlotPlain no).mp rk
    have es := (freeSlotPlain no).mp sl
    subst r; subst s
    exact ⟨(test k l x y rx sy).1 eq,fun a => (nb a.1).elim,fun a => (nb a.1).elim⟩
  · intro top k l r x lw rk rx eq
    have er := (freeSlotPlain no).mp rk
    subst r
    obtain ⟨y,ly⟩ := total (p.bank.typedAt p.right.eval jf') lw
    exact ⟨l,y,(freeSlotPlain no).mpr rfl,ly,(test k l x y rx ly).2 top eq⟩

theorem ReadPair.firstPlain (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {i V₀ : V} (bi : val f z i) (ni : ¬ ∃ j, succ j i) (iv : val D i V₀) :
    RealRoster w V₀ ∧ FreeReals w X I z g e V₀ := by
  obtain ⟨r,gr,fr,entry⟩ := p.firstData H bi iv
  have eq := (entry.resolve_right fun h => ni h.1).2
  subst V₀
  exact ⟨gr,fr⟩

theorem ReadPair.zeroRaw (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {i F₀ : V} (ia : i ∈ a) (zi : void i) (jf : val J i F₀) : val D i F₀ := by
  obtain ⟨_,_,_,step⟩ := ((p.bank.eval D J).mp p.left.eval).2.2 i F₀ ia jf
  rcases step with ⟨eq,_⟩|⟨_,⟨_,iv⟩|⟨j,ji,_⟩|⟨li,_⟩⟩
  · exact (noSelfMem H a (eq ▸ ia)).elim
  · exact iv
  · exact (zi j (succMem ji)).elim
  · exact (li.1 zi).elim

theorem ReadPair.base (H : ZF V) (p : ReadPair w a L W C E Q P A G K M X₀ B u v d f S C' E' Q' z g e D₀ T U J₀ t t' X I Y I' J J' D D')
    {i F₀ F₁ : V} (bi : val f z i) (jf : val J i F₀) (jf' : val J' i F₁)
    (zi : void i) : LetterLink w a L W E S E' d z t t' X I Y I' z i F₀ F₁ := by
  have ia := subOfLe p.height p.free.bounds.2.1 i (typed p.free.order.dom bi).2.1
  have ni : ¬ ∃ j, succ j i := fun ⟨j,ji⟩ => zi j (succMem ji)
  have ft := (p.firstPlain H bi ni (p.zeroRaw H ia zi jf)).2
  have ft' := (p.swap.firstPlain H bi ni (p.swap.zeroRaw H ia zi jf')).2
  apply p.plain H bi jf jf' ni (fun ⟨j,jz⟩ => p.zero.2 j (succMem jz))
  intro k l x y kx ly
  have test := FreeReal.kernel H ((ft.2 k x).mp kx).2 ((ft'.2 l y).mp ly).2
    p.left.letters p.right.letters p.inner (.inl (typed p.free.order.dom bi).1) p.zero.2 p.reserve
  have ker := rankZeroEquality (x := x) (y := y) H p.rows (.inl ia) zi
  exact ⟨fun eq => test.mp (ker.mp eq).2.2, fun _ eq => ker.mpr
    ⟨(typed (p.bank.typedAt p.left.eval jf) kx).2,(typed (p.bank.typedAt p.right.eval jf') ly).2,
      test.mpr eq⟩⟩


end IU4102.Native
