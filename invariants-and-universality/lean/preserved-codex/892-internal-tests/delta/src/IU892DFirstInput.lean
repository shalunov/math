import IU892DUnaryBank

/-! Assemble the actual first-arm bank for any internal t,
the good prefixes supplied by thinness and the fixed y-cylinder.
All retained positions respect the original strict bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


variable {P X U Q D' : M}

theorem first_input (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (_hp : Prefix P n c w) (hX : PowerOf X n c) (hd : ProductOf D' X c)
    (ht : MapTo t D' c) (hthin : ManyThin P n t c w) (hm : Probability mu c w)
    (hs : Word s w) (hU : Cylinder U s c) (hQ : MapTo Q w w) (hz : EmptySet z) (u : M) :
    ∃ G A B, Large P n G c w ∧
      (∀ x, x ∈ₘ X → x ∈ₘ G → ∀ m, m ∈ₘ w → ∃ l, l ∈ₘ w ∧
        ∀ k, k ∈ₘ w → l ∈ₘ k → ∀ b T, Binary b → PowerOf T k b →
          ∃ g, MapTo g m T ∧ InjectiveOn g ∧ ∀ i p, Get g i p → Usable t x U p c w) ∧
      BankAt A w ∧ BankAt B w ∧ ReadBank A B z t u U X c w ∧
      (∀ i d, Get Q i d → ∃ q j, Rate q d w ∧ Succ j d ∧ ∀ k L, ListAt A i k L →
        UnarySlot L q c mu j w k ∧
          ∀ p E, Get L p E → BorelSet E c w ∧ Budget mu E j ∧ Cheaper mu E d w ∧
            ∃ b T f, Binary b ∧ PowerOf T k b ∧ MapTo f T q ∧ Unary E f z c ∧
              ∀ x, NonmeagerTest z t u E x U c w ↔ ∃ v, Get f v z ∧ Usable t x U v c w) ∧
      (∀ g h, Selected P n B g h c w → Picks A g h w ∧
        ∃ a, Large P n a c w ∧ ∀ x, MapTo x n c → x ∈ₘ a →
          ∃ j k i l E b, Get g j k ∧ Get h j i ∧ ListAt A j k l ∧ Get l i E ∧
            TestSection b z t u E x U ∧ ¬ MeagerIn b c w) := by
  obtain ⟨G,hG,hge⟩ := hthin
  obtain ⟨A,hA,plans⟩ := unary_bank Z hw ad hc hm hQ
  obtain ⟨B,hB,hr,read⟩ := read_chosen (P := P) Z hw hX hA z t u U
  refine ⟨G,A,B,hG,?_,hA,hB,hr,?_,read⟩
  · intro x hx hxG m hmw
    exact Growth.usable_growth Z hw ad hc hd ht hx ((hge x ((hX x).mp hx)).mp hxG) hs hU hmw
  · intro i d hdi
    obtain ⟨q,hq⟩ := rate_exists Z hw (hQ.range hdi)
    obtain ⟨j,hj⟩ := Z.succ d
    refine ⟨q,j,hq,hj,?_⟩
    intro k L hl
    obtain ⟨q',j',hq',hj',hslot⟩ := plans i k d L hdi hl
    have eq := rate_eq Z hw hq' hq
    have ej := BM.succ_eq Z hj' hj
    subst j' q'
    refine ⟨hslot,?_⟩
    intro p E hp
    obtain ⟨b,T,z',R,hb,hT,hz',hR,hL⟩ := hslot
    have ez := Z.uniqEmpty hz' hz
    subst z'
    obtain ⟨he,bud⟩ := condition_read hR hL hp
    obtain ⟨F,_,g,hF,_,_,hraw,hg,_,_,hg'⟩ := hR
    obtain ⟨_,_,l,_,_,_,hL,hl',_,_,hread⟩ := hL
    obtain ⟨r,hr⟩ := hl'.total (hL.domain hp)
    have hrE := hread p r E hr hp
    obtain ⟨f,hf⟩ := hg.total (hraw.domain hrE)
    have hun := (hg' r f E hf hrE).1
    have hft := (hF f).mp (hg.range hf)
    obtain ⟨v,hv,hk⟩ := hl
    have hkw := (hA.2.1 i v hv).domain hk
    exact ⟨he,bud,cheaper Z hw (hQ.range hdi) hj bud,b,T,f,hb,hT,hft,hun,
      fun _ => unary_match_iff Z hw ad hc ht hz hb hkw hT hft hun⟩

#check first_input
#print axioms first_input
end DMeasure
end IU.SmallTests
