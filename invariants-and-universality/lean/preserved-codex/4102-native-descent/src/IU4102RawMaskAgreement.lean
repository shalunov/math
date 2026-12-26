import IU4102RawRungRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem physicalLocationUnique (H : ZF V) {w a L W i p n r r' k k' : V}
    (_hw : omega w) (lad : ladder w a L) (bank : PhysicalWordBank w L i W)
    (loc : PhysicalLocation w L W i p n r k) (loc' : PhysicalLocation w L W i p n r' k') :
    r = r' ∧ k = k' := by
  obtain ⟨t,b,nr,pt,rb,bk⟩ := loc
  obtain ⟨t',b',nr',pt',rb',bk'⟩ := loc'
  have e := ladderRankUnique lad nr' nr
  subst r'
  have e := bank.distinct r b' b rb' rb
  subst b'
  have temp := pt
  obtain ⟨ell,_,se,pref⟩ := temp
  obtain ⟨ell',_,se',pref'⟩ := pt'
  have e := succEq H se' se
  subst ell'
  have e := pastUnique H pref' pref
  subst t'
  obtain ⟨b',rb',gb⟩ := bank.wordSlots n r ell nr se
  have e := bank.distinct r b' b rb' rb
  subst b'
  exact ⟨rfl,unique gb bk bk'⟩

theorem rungAgreementAt {w a L E i f g n r x y : V} {R : V → Prop}
    (lad : ladder w a L) (gf : fam f R) (gg : fam g R)
    (nr : rel L i n r) (nx : val f n x) (ny : val g n y) :
    RungAgreement L E i f g n ↔ rel E r x y := by
  refine ⟨fun h => h r x y nr nx ny,?_⟩
  intro xy r' x' y' nr' nx' ny'
  have e := ladderRankUnique lad nr' nr
  have ex := unique gf nx' nx
  have ey := unique gg ny' ny
  subst r'; subst x'; subst y'
  exact xy

/-- Ordinary local edge data only: the raw mask of each actual path
node is compared on its own actual evaluated preceding roster.
The separate parent fields are handled by the depth induction. -/
def RawMaskAgreeAt (w L W E D D' J J' i p q n : V) : Prop :=
  ∃ r j k l S T prev prev' U V', succ j r ∧
    PhysicalLocation w L W i p n r k ∧ PhysicalLocation w L W i q n r l ∧
    val D r S ∧ val D' r T ∧ val J j prev ∧ val J' j prev' ∧
    val S k U ∧ val T l V' ∧ SelectedMatch E j U V' prev prev' ∧ SelectedMatch E j V' U prev' prev

theorem rawMaskAgreeAtExact (H : ZF V)
    {w a L W E D D' J J' i p q n r j k l S T prev prev' U V' : V}
    (hw : omega w) (lad : ladder w a L) (words : PhysicalWordBank w L i W)
    (raw : RawAddressData w a D) (raw' : RawAddressData w a D')
    (hJ : fam J (el a)) (hJ' : fam J' (el a))
    (sj : succ j r) (pk : PhysicalLocation w L W i p n r k) (ql : PhysicalLocation w L W i q n r l)
    (rs : val D r S) (rt : val D' r T) (jp : val J j prev) (jp' : val J' j prev')
    (ku : val S k U) (lv : val T l V') :
    RawMaskAgreeAt w L W E D D' J J' i p q n ↔
      SelectedMatch E j U V' prev prev' ∧ SelectedMatch E j V' U prev' prev := by
  refine ⟨?_,fun h => ⟨r,j,k,l,S,T,prev,prev',U,V',sj,pk,ql,rs,rt,jp,jp',ku,lv,h⟩⟩
  rintro ⟨r',j',k',l',S',T',prev₀,prev₁,U',V'',sj',pk',ql',rs',rt',jp₀,jp₁,ku',lv',h⟩
  obtain ⟨e,ek⟩ := physicalLocationUnique H hw lad words pk' pk
  subst r'; subst k'
  have el := (physicalLocationUnique H hw lad words ql' ql).2
  have ej := succUniq H sj' sj
  subst l'; subst j'
  have e₁ := unique raw.family rs' rs
  have e₂ := unique raw'.family rt' rt
  have e₃ := unique hJ jp₀ jp
  have e₄ := unique hJ' jp₁ jp'
  subst S'; subst T'; subst prev₀; subst prev₁
  have e₅ := unique (raw.successor r j S rs sj) ku' ku
  have e₆ := unique (raw'.successor r j T rt sj) lv' lv
  subst U'; subst V''
  exact h

end IU4102.Native
