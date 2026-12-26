import IU892DAnchors

/-! Player I fixes the initial subcylinder. A compatible opponent script then realizes almost every outcome there in the sense of category. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace BM
variable {w c r f g h q i j k m n x y z a b s t U W : M}

variable {F A H : M}

theorem first_wins (Z : ZF M) (hw : Omega w) (alf : Alphabet W w) (hr : PowerOf r w w)
    (hc : CantorSpace c w) (hH : Graph H w)
    (enum : ∀ h, (∃ i, Get H i h) ↔ ∃ n, n ∈ₘ w ∧ MapTo h n w)
    (strat : FirstStrategy F r w)
    (win : ∀ y x, Get F y x → Payoff W s x y w c A) :
    ∃ t, Word t w ∧ Sub s t ∧ ∃ b, MeagerIn b c w ∧
      ∀ v, v ∈ₘ c → Sub t v → ¬ v ∈ₘ A → v ∈ₘ b := by
  obtain ⟨U,hU⟩ := first_bank Z alf hr F s
  have response (y : M) (hy : MapTo y w w) : ∃ x, Get F y x :=
    strat.1.total ((hr y).mpr hy)
  have isScript {y x : M} (e : Get F y x) : MapTo x w w :=
    (hr _).mp (strat.1.range e)
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨f,hf⟩ := base_script Z hw
  obtain ⟨x,hx⟩ := response f hf
  have empty : ValidTo W s x f z := fun i hi => (hz i hi).elim
  obtain ⟨a,t,hprev,ht,hat,_⟩ := (win f x hx).1 z hzw empty
  have e := prev_unique Z alf hf hprev (.inl ⟨hz,rfl⟩ : Previous W s f z s)
  subst a
  have B : Board U t w := by
    constructor
    · intro i hi
      have eq := Z.uniqEmpty hi hz
      subst i
      exact ⟨f,hf,(hU z f t hzw hf).mpr ⟨x,hx,empty,ht⟩⟩
    · intro i y b hi hy hb
      obtain ⟨_,_,_,h⟩ := (hU i y b hi hy).mp hb
      exact alf.nameWord h
    · intro i y g b hi hy hg agree hb
      obtain ⟨u,hu,valid,hmove⟩ := (hU i y b hi hy).mp hb
      obtain ⟨v,hv⟩ := response g hg
      have earlier : AgreeBefore u v i := fun k hk =>
        strat.2 y g u v k hu hv (hw.closed Z hi k hk) (ag_le agree (hw.transitive Z hi k hk))
      exact (hU _ _ _ hi hg).mpr ⟨v,hv,valid_ag Z hw hi (isScript hv) hg earlier agree valid,
        play_ag hi (isScript hv) (strat.2 _ _ _ _ _ hu hv hi agree) hmove⟩
    · intro i j y b p hi hj hy hb hp hbp
      obtain ⟨u,hu,valid,hmove⟩ := (hU i y b hi hy).mp hb
      obtain ⟨g,d,hg,agree,hd,hpd,_⟩ := alf.move Z hw hy hi hp
      obtain ⟨v,hv⟩ := response g hg
      have earlier : AgreeBefore u v i := fun k hk =>
        strat.2 y g u v k hu hv (hw.closed Z hi k hk) (ag_le agree (hw.transitive Z hi k hk))
      have hv' := isScript hv
      have now := valid_ag Z hw hi hv' hg earlier agree valid
      have hmov := play_ag hi hv' (strat.2 _ _ _ _ _ hu hv hi agree) hmove
      have full := valid_next hj now ((win _ _ hv).1 i hi now) ⟨b,d,hmov,hd,sub_trans hbp hpd⟩
      have hjw := hw.1.2 i j hi hj
      obtain ⟨r',q,hr',hq,hrq,_⟩ := (win g v hv).1 j hjw full
      have e' := prev_unique Z alf hg hr' (.inr ⟨i,hj,hd⟩ : Previous W s g j d)
      subst r'
      exact ⟨g,q,hg,agree,(hU _ _ _ hjw hg).mpr ⟨v,hv,full,hq⟩,sub_trans hpd hrq⟩
  obtain ⟨e,hm,cap⟩ := B.capture Z hw hc hH enum
  refine ⟨t,alf.nameWord ht,hat,e,hm,fun v hv htv hn => ?_⟩
  by_contra hne
  obtain ⟨y,hy,hpath⟩ := cap v hv htv hne
  obtain ⟨u,hu⟩ := response y hy
  have hvalid : ValidTo W s u y w := by
    intro i hi
    obtain ⟨j,hj⟩ := Z.succ i
    have hjw := hw.1.2 i j hi hj
    obtain ⟨b,hb,_⟩ := hpath j hjw
    obtain ⟨g,hg,h,_⟩ := (hU j y b hjw hy).mp hb
    have eq := strat.1.single hg hu
    subst g
    exact h i (succ_hit hj)
  apply hn
  refine (win y u hu).2 hvalid v hv ?_
  intro i hi
  obtain ⟨b,hb,hbv⟩ := hpath i hi
  obtain ⟨g,hg,_,he⟩ := (hU i y b hi hy).mp hb
  have eq := strat.1.single hg hu
  subst g
  exact ⟨b,he,hbv⟩

#check first_wins
#print axioms first_wins
end BM
end IU.SmallTests
