import IU4102CodeChildren
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def ChildPair (L p q : V) : Prop :=
  ∃ i x j y k, pair p i x ∧ pair q j y ∧ CodeChild L i x k j y

def childPairF (L p q : Nat) : F :=
  ex <| ex <| ex <| ex <| ex <| both (pairF (p+5) 4 3) <|
    both (pairF (q+5) 2 1) (codeChildF (L+5) 4 3 0 2 1)

theorem childPairS (s : Nat → V) (L p q : Nat) :
    sat (childPairF L p q) s ↔ ChildPair (s L) (s p) (s q) := by
  simp only [childPairF,ChildPair,exS,andS,pairS,codeChildS,push]

def NextDescendant (L P q : V) : Prop := ∃ p, p ∈ P ∧ ChildPair L p q

def nextDescendantF (L P q : Nat) : F :=
  ex (both (.mem 0 (P+1)) (childPairF (L+1) 0 (q+1)))

theorem nextDescendantS (s : Nat → V) (L P q : Nat) :
    sat (nextDescendantF L P q) s ↔ NextDescendant (s L) (s P) (s q) := by
  simp only [nextDescendantF,NextDescendant,exS,andS,sat,childPairS,push]

def DescendantLayer (L U P S : V) : Prop :=
  ∀ q, q ∈ S ↔ q ∈ U ∧ NextDescendant L P q

def descendantLayerF (L U P S : Nat) : F :=
  .all (iffF (.mem 0 (S+1)) (both (.mem 0 (U+1)) (nextDescendantF (L+1) (P+1) 0)))

theorem descendantLayerS (s : Nat → V) (L U P S : Nat) :
    sat (descendantLayerF L U P S) s ↔ DescendantLayer (s L) (s U) (s P) (s S) := by
  simp only [descendantLayerF,DescendantLayer,sat,iffS,andS,nextDescendantS,push]

def DescendantStep (L U S₀ n R S : V) : Prop :=
  (void n ∧ S = S₀) ∨ ∃ k T, succ k n ∧ val R k T ∧ DescendantLayer L U T S

def descendantStepF (L U S₀ n R S : Nat) : F :=
  alt (both (voidF n) (.eq S S₀)) <| ex <| ex <|
    both (succF 1 (n+2)) <| both (valF (R+2) 1 0) (descendantLayerF (L+2) (U+2) 0 (S+2))

theorem descendantStepS (s : Nat → V) (L U S₀ n R S : Nat) :
    sat (descendantStepF L U S₀ n R S) s ↔ DescendantStep (s L) (s U) (s S₀) (s n) (s R) (s S) := by
  simp only [descendantStepF,DescendantStep,orS,andS,voidS,sat,exS,succS,valS,descendantLayerS,push]

def DescendantRun (w L U z root B : V) : Prop :=
  (graph B (el w) (fun S => sub S U)) ∧
  (∃ S, val B z S ∧ two S root root) ∧
  ∀ k n T S, succ k n → val B k T → val B n S → DescendantLayer L U T S

/-- Model-internal layer bank of all finite downward walks, for exactly
one actual root. Foundation and Replacement form the layers, not a
choice of representatives or an external ω iteration. -/
theorem actualDescendantRun (H : ZF V) {w L U z root : V}
    (hw : omega w) (zw : z ∈ w) (zz : void z) (ru : root ∈ U) :
    ∃ B, DescendantRun w L U z root B := by
  obtain ⟨S₀,e₀⟩ := H.2.2.2.1 root root
  obtain ⟨P,eP⟩ := H.2.2.2.2.2.1 U
  have S₀P : S₀ ∈ P := (eP S₀).mpr (fun x h => (((e₀ x).mp h).elim id id).symm ▸ ru)
  have ow := omegaOrd H hw
  have fn : stepFn (DescendantStep L U S₀) w P := by
    intro n nw R h
    rcases natCases H hw n nw with e|⟨k,_,sk⟩
    · exact ⟨S₀,S₀P,fun Z _ => ⟨fun h' => h'.elim And.right
        (fun ⟨j,_,sj,_,_⟩ => (e j ((sj j).mpr (.inr rfl))).elim),fun y => .inl ⟨e,y⟩⟩⟩
    · obtain ⟨T,kT⟩ := total h ((sk k).mpr (.inr rfl))
      obtain ⟨S,eS⟩ := sep H U (NextDescendant L T) (nextDescendantF 1 2 0)
        (push L fun _ => T) (by intro; simp only [nextDescendantS,push])
      refine ⟨S,(eP S).mpr (fun q h' => ((eS q).mp h').1),fun Z _ => ⟨?_,fun y =>
        .inr ⟨k,T,sk,kT,y.symm ▸ eS⟩⟩⟩
      rintro (⟨eq,_⟩|⟨j,T',sj,jT',h'⟩)
      · exact (eq k ((sk k).mpr (.inr rfl))).elim
      · have eq := succUniq H sj sk
        subst j
        have eq := unique h jT' kT
        subst T'
        exact ext H fun q => (h' q).trans (eS q).symm
  obtain ⟨B,hB,rec⟩ := play H ow _ (descendantStepF 3 4 5 2 1 0)
    (push L (push U fun _ => S₀)) (by intros; simp only [descendantStepS,push]) fn
  refine ⟨B,retype hB (fun _ y v => (eP y).mp (typed hB v).2),?_,?_⟩
  · obtain ⟨S,zs⟩ := total hB zw
    obtain ⟨R,r⟩ := pastExists H B z
    rcases rec z zw R r S zs with ⟨_,e⟩|⟨k,_,sk,_,_⟩
    · exact ⟨S,zs,e.symm ▸ e₀⟩
    · exact (zz k ((sk k).mpr (.inr rfl))).elim
  · intro k n T S sk kt ns
    obtain ⟨R,r⟩ := pastExists H B n
    rcases rec n (typed hB ns).1 R r S ns with ⟨e,_⟩|⟨j,T',sj,jT',h'⟩
    · exact (e k ((sk k).mpr (.inr rfl))).elim
    · have e := succUniq H sj sk
      subst j
      exact (unique hB ((valPast r).mp jT').2 kt) ▸ h'

def LayoutEquivalent (E p q : V) : Prop :=
  ∃ i x y, pair p i x ∧ pair q i y ∧ rel E i x y

def layoutEquivalentF (E p q : Nat) : F :=
  ex <| ex <| ex <| both (pairF (p+3) 2 1) <| both (pairF (q+3) 2 0) (relF (E+3) 2 1 0)

theorem layoutEquivalentS (s : Nat → V) (E p q : Nat) :
    sat (layoutEquivalentF E p q) s ↔ LayoutEquivalent (s E) (s p) (s q) := by
  simp only [layoutEquivalentF,LayoutEquivalent,exS,andS,pairS,relS,push]

def LayerSimulation (E S T : V) : Prop :=
  ∀ p, p ∈ S → ∃ q, q ∈ T ∧ LayoutEquivalent E p q

def layerSimulationF (E S T : Nat) : F :=
  .all <| .imp (.mem 0 (S+1)) <| ex (both (.mem 0 (T+2)) (layoutEquivalentF (E+2) 1 0))

theorem layerSimulationS (s : Nat → V) (E S T : Nat) :
    sat (layerSimulationF E S T) s ↔ LayerSimulation (s E) (s S) (s T) := by
  simp only [layerSimulationF,LayerSimulation,sat,exS,andS,layoutEquivalentS,push]

theorem childLayerSimulation (H : ZF V) {w a L C E Q U P T S V' : V}
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (domain : ∀ p, p ∈ U ↔ RankedCode C a p)
    (pU : sub P U) (tU : sub T U) (left : DescendantLayer L U P S)
    (right : DescendantLayer L U T V') (pre : LayerSimulation E P T) :
    LayerSimulation E S V' := by
  intro q qS
  obtain ⟨_,p,pP,i,x,j,y,k,ip,jq,cy⟩ := (left q).mp qS
  obtain ⟨p',pT,i',x',y',pp,p'p,xy⟩ := pre p pP
  obtain ⟨ie,xe⟩ := pairInj pp ip
  subst i'; subst x'
  obtain ⟨k',y'',cy',yy⟩ := codeChildTransport H tw (by
    obtain ⟨r,x',ra,_,pr⟩ := (domain p).mp (pU p pP)
    exact (pairInj pr ip).1 ▸ ra) xy cy
  have ia : le i a := by
    obtain ⟨r,y'',ra,_,pr⟩ := (domain p').mp (tU p' pT)
    exact (pairInj pr p'p).1 ▸ ra
  obtain ⟨ji,cy''⟩ := codeChildTyped H lad tw ia ((relSame H tw ia).mp xy).2.1 cy'
  obtain ⟨q',pq'⟩ := pairExists H j y''
  exact ⟨q',(right q').mpr ⟨(domain q').mpr ⟨j,y'',.inl (subOfLe ha ia j ji),cy'',pq'⟩,
    p',pT,i,y',j,y'',k',p'p,pq',cy'⟩,j,y,y'',jq,pq',yy⟩

end IU4102.Native
