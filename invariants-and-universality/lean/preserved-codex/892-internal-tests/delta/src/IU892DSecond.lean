import IU892DFirst

/-! Player II responds to any opening. The corresponding error set covers the payoff set on the entire original cylinder. -/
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

theorem second_wins (Z : ZF M) (hw : Omega w) (alf : Alphabet W w) (hr : PowerOf r w w)
    (hc : CantorSpace c w) (hH : Graph H w)
    (enum : ∀ h, (∃ i, Get H i h) ↔ ∃ n, n ∈ₘ w ∧ MapTo h n w)
    (hs : Word s w) (ha : Sub A c)
    (strat : SecondStrategy F r w)
    (win : ∀ x y, Get F x y → ¬ Payoff W s x y w c A) :
    ∃ b, MeagerIn b c w ∧ ∀ v, v ∈ₘ A → Sub s v → v ∈ₘ b := by
  obtain ⟨U,hU⟩ := second_bank Z alf hr F hs
  have response (x : M) (hx : MapTo x w w) : ∃ y, Get F x y :=
    strat.1.total ((hr x).mpr hx)
  have isScript {x y : M} (e : Get F x y) : MapTo y w w :=
    (hr _).mp (strat.1.range e)
  have prior {x x' y y' i : M} (hi : i ∈ₘ w) (hxy : Get F x y) (hxy' : Get F x' y')
      (agree : AgreeBefore x x' i) : AgreeBefore y y' i :=
    fun k hk => strat.2 _ _ _ _ _ hxy hxy' (hw.closed Z hi k hk)
      (ag_le agree (hw.transitive Z hi k hk)) (agree k hk)
  have B : Board U s w := by
    constructor
    · intro i hi
      obtain ⟨x,hx⟩ := base_script Z hw
      obtain ⟨y,hy⟩ := response x hx
      exact ⟨x,hx,(hU i x s (empty_in Z hw hi) hx).mpr
        ⟨y,hy,fun k hk => (hi k hk).elim,.inl ⟨hi,rfl⟩⟩⟩
    · intro i x a hi hx h
      obtain ⟨_,_,_,he⟩ := (hU i x a hi hx).mp h
      exact prev_word alf hs he
    · intro i x g b hi hx hg agree hb
      obtain ⟨u,hu,valid,hprev⟩ := (hU i x b hi hx).mp hb
      obtain ⟨v,hv⟩ := response g hg
      have earlier := prior hi hu hv agree
      exact (hU _ _ _ hi hg).mpr ⟨v,hv,valid_ag Z hw hi hg (isScript hv) agree earlier valid,
        prev_ag Z hw hi (isScript hv) earlier hprev⟩
    · intro i j x b p hi hj hx hb hp hbp
      obtain ⟨u,hu,valid,hprev⟩ := (hU i x b hi hx).mp hb
      obtain ⟨g,d,hg,agree,hd,hpd,hlen⟩ := alf.move Z hw hx hi hp
      obtain ⟨v,hv⟩ := response g hg
      have earlier := prior hi hu hv agree
      have now := valid_ag Z hw hi hg (isScript hv) agree earlier valid
      have legI : LegalI W s g v i :=
        ⟨b,d,prev_ag Z hw hi (isScript hv) earlier hprev,hd,sub_trans hbp hpd,hlen⟩
      have legII := second_legal Z hw hi (win g v hv) now legI
      have full := valid_next hj now legI legII
      obtain ⟨l,q,hl,hq,hlq⟩ := legII
      have eq := alf.unique hg hl hd
      subst l
      exact ⟨g,q,hg,agree,(hU _ _ _ (hw.1.2 i j hi hj) hg).mpr
        ⟨v,hv,full,.inr ⟨i,hj,hq⟩⟩,sub_trans hpd hlq⟩
  obtain ⟨e,hm,cap⟩ := B.capture Z hw hc hH enum
  refine ⟨e,hm,fun v hva hsv => ?_⟩
  by_contra hne
  have hvc := ha _ hva
  obtain ⟨x,hx,hpath⟩ := cap v hvc hsv hne
  obtain ⟨y,hy⟩ := response x hx
  have turns (i : M) (hi : i ∈ₘ w) :
      (LegalI W s x y i ∧ LegalII W x y i) ∧ ∃ a, Plays W x i a ∧ Sub a v := by
    obtain ⟨j,hj⟩ := Z.succ i
    have hjw := hw.1.2 i j hi hj
    obtain ⟨b,hb,hbv⟩ := hpath j hjw
    obtain ⟨g,hg,h,hprev⟩ := (hU j x b hjw hx).mp hb
    have eq := strat.1.single hg hy
    subst g
    have ht := h i (succ_hit hj)
    obtain ⟨a,d,hx',hd,had⟩ := id ht.2
    have eq' := prev_unique Z alf (isScript hy) hprev (.inr ⟨i,hj,hd⟩ : Previous W s y j d)
    subst d
    exact ⟨ht,a,hx',sub_trans had hbv⟩
  have whole : ValidTo W s x y w := fun i hi => (turns i hi).1
  have follow : Follows W x w v := fun i hi => (turns i hi).2
  refine win x y hy ⟨fun i hi _ => (whole i hi).1,fun _ t ht he => ?_⟩
  exact follows_unique Z hc alf hx whole hvc ht follow he ▸ hva

#check second_wins
#print axioms second_wins
end BM
end IU.SmallTests
