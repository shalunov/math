import IU892DMatch

/-! Simultaneous second-arm data from an arbitrary graph pair.
The two large events retain the original quantifier order. No
fraction limit or selection hypothesis is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


variable {P X U Q R D' : M}

theorem second_input (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (_hp : Prefix P n c w) (hX : PowerOf X n c) (hd : ProductOf D' X c)
    (ht : MapTo t D' c) (hthin : ManyThin P n t c w)
    (hu : MapTo u X c) (havoid : Avoids P n u c w) (hm : Probability mu c w)
    (hs : Word s w) (hU : Cylinder U s c) (hQ : MapTo Q w w) (hz : ¬ EmptySet z) :
    ∃ atoms rest G R A B, PointMasses atoms mu c w ∧ CountableIn atoms w ∧
      BorelSet atoms c w ∧ DiffSet rest c atoms ∧ BorelSet rest c w ∧
      Large P n G c w ∧ Large P n R c w ∧
      (∀ x, x ∈ₘ X → (x ∈ₘ R ↔ ∃ v, Get u x v ∧ v ∈ₘ rest)) ∧
      (∀ x, x ∈ₘ X → x ∈ₘ G → ∀ m, m ∈ₘ w → ∃ l, l ∈ₘ w ∧
        ∀ k, k ∈ₘ w → l ∈ₘ k → ∀ b T, Binary b → PowerOf T k b →
          ∃ g, MapTo g m T ∧ InjectiveOn g ∧ ∀ i p, Get g i p → Usable t x U p c w) ∧
      BankAt A w ∧ BankAt B w ∧ ReadBank A B z t u U X c w ∧
      (∀ i d, Get Q i d → ∃ b r H j h, FixedPalette rest mu d w b r H j ∧
        h ∈ₘ w ∧ Positive h ∧ CardAs h H ∧
        (∀ v, v ∈ₘ rest → ∃! p, p ∈ₘ H ∧ Sub p v) ∧
        ∀ k L T, ListAt A i k L → PowerOf T k b → ColorList L T H rest c mu d j w) ∧
      (∀ b T H k F N d j x v, Binary b → k ∈ₘ w → PowerOf T k b →
        MapTo F T H → ColorTest N F rest c mu d j w → Get u x v →
        (NonmeagerTest z t u N x U c w ↔
          v ∈ₘ rest ∧ ∃ p q, Get F p q ∧ Sub q v ∧ Usable t x U p c w)) ∧
      (∀ g h, Selected P n B g h c w → Picks A g h w ∧
        ∃ a, Large P n a c w ∧ ∀ x, MapTo x n c → x ∈ₘ a →
          ∃ j k i l E b, Get g j k ∧ Get h j i ∧ ListAt A j k l ∧ Get l i E ∧
            TestSection b z t u E x U ∧ ¬ MeagerIn b c w) := by
  obtain ⟨atoms,rest,hp,hcnt,hba,hrest,hbr,hn⟩ := point_masses Z hw hc hm
  obtain ⟨R,hR,hread⟩ := havoid atoms hba.1 hcnt
  obtain ⟨G,hG,hge⟩ := hthin
  obtain ⟨A,hA,plans⟩ := color_bank Z hw ad hc hm hbr hn hQ
  obtain ⟨B,hB,hr,read⟩ := read_chosen (P := P) Z hw hX hA z t u U
  refine ⟨atoms,rest,G,R,A,B,hp,hcnt,hba,hrest,hbr,hG,hR,?_,?_,hA,hB,hr,?_,?_,read⟩
  · intro x hx
    rw [hread x ((hX x).mp hx)]
    exact ⟨fun ⟨v,hv,h⟩ => ⟨v,hv,(hrest v).mpr ⟨hu.range hv,h⟩⟩,
      fun ⟨v,hv,h⟩ => ⟨v,hv,((hrest v).mp h).2⟩⟩
  · intro x hx hxG m hmw
    exact Growth.usable_growth Z hw ad hc hd ht hx ((hge x ((hX x).mp hx)).mp hxG) hs hU hmw
  · intro i d hdi
    obtain ⟨b,r,H,j,hpal⟩ := fix_depth Z hw hc hm hbr hn (hQ.range hdi)
    obtain ⟨_,hb,hrw,_,_,hH⟩ := id hpal
    obtain ⟨h,hh,hpos,hcard⟩ := palette_finite Z hw hb hrw hH
    obtain ⟨b',hb',hc'⟩ := hc
    have e := BaireCat.same_binary Z hb' hb
    subst b'
    exact ⟨b,r,H,j,h,hpal,hh,hpos,hcard,fun v hv =>
      palette_unique Z hw hc' hrw hH (hbr.1 _ hv),fun k L T hl hT =>
        plan_at_palette Z hw hpal hT (plans i k d L hdi hl)⟩

  · intro b T H k F N d j x v hb hk hT hF hN hv
    exact match_iff Z hw ad hc ht hu hz hv hb hk hT hF hN

#check second_input
#print axioms second_input
end DMeasure
end IU.SmallTests
