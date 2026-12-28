import IU4101InternalOutputDictionary
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

def BelowHistory (G r q : V) : Prop :=
  ∀ j p : V, val r j p → Below G q p

def belowHistoryF (G r q : Nat) : IU4102.F :=
  .all (.all (.imp (valF (r+2) 1 0) (valF (G+2) (q+2) 0)))

theorem belowHistoryS (s : Nat → V) (G r q : Nat) :
    sat (belowHistoryF G r q) s ↔ BelowHistory (s G) (s r) (s q) := by
  simp only [belowHistoryF,BelowHistory,Below,sat,valS,push]

def ChoiceSet (P G p₀ r D C : V) : Prop :=
  ∀ q : V, q ∈ C ↔ q ∈ P ∧ q ∈ D ∧ Below G q p₀ ∧ BelowHistory G r q

def choiceSetF (P G p₀ r D C : Nat) : IU4102.F :=
  .all (iffF (.mem 0 (C+1)) (both (.mem 0 (P+1)) (both (.mem 0 (D+1))
    (both (valF (G+1) 0 (p₀+1)) (belowHistoryF (G+1) (r+1) 0)))))

theorem choiceSetS (s : Nat → V) (P G p₀ r D C : Nat) :
    sat (choiceSetF P G p₀ r D C) s ↔ ChoiceSet (s P) (s G) (s p₀) (s r) (s D) (s C) := by
  simp only [choiceSetF,ChoiceSet,Below,sat,iffS,andS,valS,belowHistoryS,push]

theorem choiceSet_exists (H : ZF V) (P G p₀ r D : V) :
    ∃ C : V, ChoiceSet P G p₀ r D C := by
  exact sep H P (fun q => q ∈ D ∧ Below G q p₀ ∧ BelowHistory G r q)
    (both (.mem 0 1) (both (valF 2 0 3) (belowHistoryF 2 4 0)))
    (push D (push G (push p₀ fun _ => r)))
    (by intros; simp only [Below,andS,sat,valS,belowHistoryS,push])

def ChainStep (w P G p₀ D f i r y : V) : Prop :=
  (i ∉ w ∧ y = p₀) ∨
  (i ∈ w ∧ ∃ d C : V, val D i d ∧ ChoiceSet P G p₀ r d C ∧ val f C y)

def chainStepCode : IU4102.F :=
  alt (both (.imp (.mem 1 3) .bot) (.eq 0 6))
    (both (.mem 1 3) (ex (ex (both (valF 9 3 1)
      (both (choiceSetF 6 7 8 4 1 0) (valF 10 0 2))))))

def chainStepArgs (w P G p₀ D f : V) : Nat → V :=
  push w (push P (push G (push p₀ (push D fun _ => f))))

theorem chainStepRead (w P G p₀ D f i r y : V) :
    FuncStep chainStepCode (chainStepArgs w P G p₀ D f) i r y ↔
      ChainStep w P G p₀ D f i r y := by
  simp only [FuncStep,chainStepCode,chainStepArgs,ChainStep,
    orS,andS,exS,valS,choiceSetS,sat,push]

theorem chainStep_inside {w P G p₀ D f i r y : V}
    (select : ∀ C z : V, val f C z → z ∈ C)
    (step : ChainStep w P G p₀ D f i r y) (iw : i ∈ w) :
    y ∈ P ∧ Below G y p₀ ∧ BelowHistory G r y ∧ ∃ d, val D i d ∧ y ∈ d := by
  rcases step with ⟨n,_⟩|⟨_,d,C,hD,hC,hf⟩
  · exact (n iw).elim
  · obtain ⟨hp,hd,hp₀,pr⟩ := (hC y).mp (select C y hf)
    exact ⟨hp,hp₀,pr,d,hD,hd⟩


theorem countable_dense_chain (H : ZF V) (ac : IU4101.ChoiceInside V)
    {w P G D p₀ : V} (hw : omega w) (fr : Frame P G) (hp : p₀ ∈ P)
    (Dg : fam D (el w)) (dense : ∀ i d : V, val D i d → Dense P G d) :
    ∃ g : V, maps g w P ∧
      (∀ i p : V, val g i p → Below G p p₀ ∧ ∃ d, val D i d ∧ p ∈ d) ∧
      ∀ i j p q : V, i ∈ j → val g i p → val g j q → Below G q p := by
  classical
  obtain ⟨S,hS⟩ := H.2.2.2.2.2.1 P
  obtain ⟨A,hA⟩ := sep H S (fun C => ¬ void C)
    (.imp (voidF 0) .bot) (fun _ => P)
    (by intros; simp only [voidS,sat,push])
  obtain ⟨f,hf,fs⟩ := ac A (fun C h => ((hA C).mp h).2)
  let args := chainStepArgs w P G p₀ D f
  have ow := omegaOrd H hw
  have tot : RecTotal chainStepCode args w := by
    intro i r _ rr
    by_cases iw : i ∈ w
    · obtain ⟨d,di⟩ := total Dg iw
      obtain ⟨C,hC⟩ := choiceSet_exists H P G p₀ r d
      have nonempty : ¬ void C := by
        have existsLower : ∃ q, q ∈ P ∧ Below G q p₀ ∧ BelowHistory G r q := by
          rcases natCases H hw i iw with iz|⟨j,jw,ji⟩
          · refine ⟨p₀,hp,fr.1 p₀ hp,fun k v h => ?_⟩
            exact (iz k (typed rr.1 h).1).elim
          · obtain ⟨q,jq⟩ := total rr.1 (succMem ji)
            obtain ⟨b,rb,step⟩ := rr.2 j q (succMem ji) jq
            have old := chainStep_inside fs ((chainStepRead w P G p₀ D f j b q).mp step) jw
            refine ⟨q,old.1,old.2.1,fun k u ku => ?_⟩
            rcases (ji k).mp (typed rr.1 ku).1 with kj|ke
            · exact old.2.2.1 k u ((valPast rb).mpr ⟨kj,ku⟩)
            · subst k
              have e := unique rr.1 ku jq
              exact e.symm ▸ fr.1 q old.1
        obtain ⟨q,hq,q₀,hist⟩ := existsLower
        obtain ⟨p,pp,pq,pd⟩ := dense i d di q hq
        exact fun empty => empty p ((hC p).mpr ⟨pp,pd,fr.2 p q p₀ pp hq hp pq q₀,
          fun j t v => by
            have qt := hist j t v
            -- A predecessor of the current sequence was produced by the same legal step.
            have tj := (typed rr.1 v).1
            have tw := ow.1 i iw j tj
            obtain ⟨u,_,rule⟩ := rr.2 j t tj v
            have tP := (chainStep_inside fs ((chainStepRead w P G p₀ D f j u t).mp rule) tw).1
            exact fr.2 p q t pp hq tP pq qt⟩)
      have cA : C ∈ A := (hA C).mpr ⟨(hS C).mpr (fun q hq => ((hC q).mp hq).1),nonempty⟩
      obtain ⟨y,cy⟩ := total hf cA
      refine ⟨y,fun z => (chainStepRead w P G p₀ D f i r z).trans ⟨?_,?_⟩⟩
      · rintro (⟨n,_⟩|⟨_,d',C',di',cc,fx⟩)
        · exact (n iw).elim
        · have ed := unique Dg di' di
          subst d'
          have ec : C' = C := ext H fun q => (cc q).trans (hC q).symm
          subst C'
          exact unique hf fx cy
      · intro e
        exact .inr ⟨iw,d,C,di,hC,e.symm ▸ cy⟩
    · exact ⟨p₀,fun z => (chainStepRead w P G p₀ D f i r z).trans
        ⟨fun h => h.elim And.right (fun e => (iw e.1).elim),
          fun e => .inl ⟨iw,e⟩⟩⟩
  obtain ⟨g,gr⟩ := internalFunctionalRecursion H ow tot w (.inr rfl)
  have inside (i p : V) (v : val g i p) :
      p ∈ P ∧ Below G p p₀ ∧ ∃ d, val D i d ∧ p ∈ d := by
    have iw := (typed gr.1 v).1
    obtain ⟨r,_,step⟩ := gr.2 i p iw v
    obtain ⟨pP,pp₀,_,hit⟩ := chainStep_inside fs
      ((chainStepRead w P G p₀ D f i r p).mp step) iw
    exact ⟨pP,pp₀,hit⟩
  have gm : maps g w P := by
    refine ⟨?_,gr.1.2⟩
    intro p pg
    obtain ⟨i,x,iw,_,e⟩ := gr.1.1 p pg
    exact ⟨i,x,iw,(inside i x ⟨p,pg,e⟩).1,e⟩
  refine ⟨g,gm,fun i p v => (inside i p v).2,?_⟩
  intro i j p q ij ip jq
  have jw := (typed gm jq).1
  obtain ⟨r,hr,rule⟩ := gr.2 j q jw jq
  exact (chainStep_inside fs ((chainStepRead w P G p₀ D f j r q).mp rule) jw).2.2.1 i p
    ((valPast hr).mpr ⟨ij,ip⟩)

theorem countable_filter (H : ZF V) (ac : IU4101.ChoiceInside V)
    {w P G D p₀ : V} (hw : omega w) (fr : Frame P G) (hp : p₀ ∈ P)
    (Dg : fam D (el w)) (dense : ∀ i d : V, val D i d → Dense P G d) :
    ∃ F : V, DirectedFilter P G F ∧ p₀ ∈ F ∧
      ∀ i d : V, val D i d → ∃ p : V, p ∈ F ∧ p ∈ d := by
  obtain ⟨g,gm,hit,mono⟩ := countable_dense_chain H ac hw fr hp Dg dense
  obtain ⟨F,hF⟩ := sep H P (fun p => ∃ i q, val g i q ∧ Below G q p)
    (ex (ex (both (valF 3 1 0) (valF 4 0 2)))) (push g fun _ => G)
    (by intros; simp only [Below,exS,andS,valS,push])
  have inF (i q : V) (v : val g i q) : q ∈ F :=
    (hF q).mpr ⟨(typed gm v).2,i,q,v,fr.1 q (typed gm v).2⟩
  have tops : p₀ ∈ F := by
    obtain ⟨z,zw,_⟩ := hw.1.1
    obtain ⟨q,v⟩ := total gm zw
    exact (hF p₀).mpr ⟨hp,z,q,v,(hit z q v).1⟩
  refine ⟨F,⟨fun p h => ((hF p).mp h).1,?_⟩,tops,?_⟩
  · intro p q pf qf
    obtain ⟨pp,i,u,iu,up⟩ := (hF p).mp pf
    obtain ⟨qq,j,v,jv,vq⟩ := (hF q).mp qf
    have it := typed gm iu
    have jt := typed gm jv
    have ow := omegaOrd H hw
    rcases compareOrd H (ordMember ow it.1) (ordMember ow jt.1) with (ij|ie)|ji
    · exact ⟨v,inF j v jv,fr.2 v u p jt.2 it.2 pp (mono i j u v ij iu jv) up,vq⟩
    · subst j
      have eq := unique gm jv iu
      subst v
      exact ⟨u,inF i u iu,up,vq⟩
    · exact ⟨u,inF i u iu,up,fr.2 u v q it.2 jt.2 qq (mono j i v u ji jv iu) vq⟩
  · intro i d v
    obtain ⟨q,iq⟩ := total gm (typed Dg v).1
    obtain ⟨d',of',hd⟩ := (hit i q iq).2
    exact ⟨q,inF i q iq,unique Dg of' v ▸ hd⟩

end IU4101CodedForce
