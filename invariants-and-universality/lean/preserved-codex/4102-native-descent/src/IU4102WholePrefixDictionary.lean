import IU4102OccurrenceDictionary
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- On the *entire* raw P_u-class of D₀, its one fixed physical diagram
supplies an internal first-occurrence index for every old rank label of
every diagram in the class. This is the fixed-representative dictionary
step of the printed interval upper bound. It uses no good-prefix or
injective-roster hypothesis. -/
theorem wholePrefixDictionary (H : ZF V) {w a L C E Q W A G K M P X B R u D₀ J₀ : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (hB : fam B (el X))
    (eB : ∀ D J, val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J)
    (cut : ∀ D E', D ∈ X → E' ∈ X →
      (meet R u D E' ↔ ∀ i, i ∈ u → EvaluatedMatch B E i D E'))
    (ua : le u a) (j₀ : val B D₀ J₀) :
    ∃ F', graph F' (OccurrenceDomain C E J₀ u) (el w) ∧
      (∀ D J i f k x, D ∈ X → meet R u D₀ D → val B D J →
        i ∈ u → val J i f → val f k x → ∃ p n, pair p i x ∧ val F' p n) ∧
      ∀ i x y p q n m, pair p i x → pair q i y → val F' p n → val F' q m →
        (n = m ↔ rel E i x y) := by
  have ⟨d₀,e₀⟩ := (eB D₀ J₀).mp j₀
  have types (i g : V) (ig : val J₀ i g) := (e₀.2 i g (typed e₀.1 ig).1 ig).choose_spec.2.1
  obtain ⟨F',hF,eF⟩ := occurrenceDictionary (C := C) (E := E) (u := u) H hw e₀.1 types
  refine ⟨F',hF,?_,?_⟩
  · intro D J i f k x dX same dj iu if' kx
    obtain ⟨J',J'',g,f',b',b'',ig,if'',_,m⟩ := ((cut D₀ D d₀ dX).mp same) i iu
    have e := unique hB b' j₀
    subst J'
    have e := unique hB b'' dj
    subst J''
    have eval := ((eB D J).mp dj).2
    have e := unique eval.1 if'' if'
    subst f'
    obtain ⟨n,y,ny,xy⟩ := m k x kx
    obtain ⟨p,px⟩ := pairExists H i x
    have typ := (eval.2 i f (typed eval.1 if').1 if').choose_spec.2.1
    obtain ⟨r,pr⟩ := total hF ⟨i,x,g,iu,(typed typ kx).2,px,ig,n,y,ny,xy⟩
    exact ⟨p,r,px,pr⟩
  · intro i x y p q n m px qy pn qm
    obtain ⟨⟨i',x',g',iu,_,py,_,_⟩,i'',x'',g,pz,ig,fn⟩ := (eF p n).mp pn
    obtain ⟨_,j'',y'',h,qz,jh,fm⟩ := (eF q m).mp qm
    have ⟨e1,e2⟩ := pairInj py px
    have ⟨e3,e4⟩ := pairInj pz px
    have ⟨e5,e6⟩ := pairInj qz qy
    subst i'; subst x'; subst i''; subst x''; subst j''; subst y''
    have e := unique e₀.1 jh ig
    subst h
    exact firstOccurrenceReflect H hw ha lad tw (.inl (subOfLe ha ua i iu)) (types i g ig) fn fm

end IU4102.Native
