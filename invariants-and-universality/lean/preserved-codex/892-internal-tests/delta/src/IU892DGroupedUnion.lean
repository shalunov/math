import IU892DGroupedMerge

/-! Every cylinder now contains a nonmeager piece of the very same
chosen union. Its Baire property yields the actual final category step. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.Grouped
open Paste
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q P G R S J' W K g h v C T D' : M}

theorem union_step (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hq : Get P n q) (hem : EmptySet q) (hm : Succ m n)
    (hT : ∀ r, MapTo r m c → (r ∈ₘ T ↔ ChosenAt A g h r w))
    (hits : ∀ s, Word s w → ∃ b U, Cylinder U s c ∧
      (∀ y, y ∈ₘ b → y ∈ₘ U ∧ ∃ r, Child r x n y c ∧ ChosenAt A g h r w) ∧
      ¬ MeagerIn b c w) : Step P T x n c w := by
  obtain ⟨a,ha⟩ := Z.cut c (fun e => ∃ r, Child r (e (param x)) (e (param n)) (e arg)
    (e (param c)) ∧ r ∈ₘ e (param T)) (by apply D.ex; apply D.conj; apply D.Child; apply D.atom)
  change ∀ y, y ∈ₘ a ↔ y ∈ₘ c ∧ ∃ r, Child r x n y c ∧ r ∈ₘ T at ha
  have hit : HitsEveryWord a c w := by
    intro s hs
    obtain ⟨b,U,hU,hb,hn⟩ := hits s hs
    refine ⟨b,?_,fun y hy => ((hU y).mp (hb y hy).1).2,hn⟩
    intro y hy
    obtain ⟨hyU,r,hr,he⟩ := hb y hy
    obtain ⟨j,hj,hmap,_⟩ := id hr
    have ej := BM.succ_eq Z hj hm
    subst j
    exact (ha y).mpr ⟨((hU y).mp hyU).1,r,hr,(hT r hmap).mpr he⟩
  obtain ⟨e,he,hd⟩ := all_word_test_capture Z hw ad hc
    (A := a) (fun y hy => ((ha y).mp hy).1) hit
  refine ⟨q,e,hq,?_,.inl ⟨hem,he⟩⟩
  intro y
  rw [hd y,ha y]
  exact and_congr_right fun hy => not_congr ⟨And.right,fun h => ⟨hy,h⟩⟩

theorem assemble (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hP : Prefix P m c w) (hm : Succ m n) (hq : Get P n q) (hem : EmptySet q)
    (hJ : ListsPairs J w) (hW : ListsWords W w) (hA : BankAt A w)
    (hz : EmptySet z) (ht : Avoid.ChildTable t n c)
    (hF : Graph F w) (hG : Graph G w) (hK : Graph K w)
    (code : ∀ i B, Get F i B → Code A J W z t H c w i B)
    (sel : ∀ i B g h, Get F i B → Get G i g → Get K i h → Selected P n B g h c w)
    (mg : Merge J G g w) (mh : Merge J K h w)
    (hS : Graph S w)
    (events : ∀ i a B g h, Get S i a → Get F i B → Get G i g → Get K i h → ChosenSet a H B g h w)
    (common : ∃ b, Large P n b c w ∧ ∀ x, MapTo x n c → x ∈ₘ b → ∀ i a, Get S i a → x ∈ₘ a) :
    Selected P m A g h c w := by
  obtain ⟨b,hb,hall⟩ := common
  obtain ⟨L,hL⟩ := Z.maps m c
  obtain ⟨T,hT⟩ := Z.cut L (fun e => ChosenAt (e (param A)) (e (param g)) (e (param h))
    (e arg) (e (param w))) (by apply D.ChosenAt)
  have hend (r : M) (hr : MapTo r m c) : r ∈ₘ T ↔ ChosenAt A g h r w :=
    (hT r).trans ⟨And.right,fun h => ⟨(hL r).mpr hr,h⟩⟩
  have hn := hw.closed Z hP.1 _ (BM.succ_hit hm)
  obtain ⟨V,hV⟩ := Z.lastStep P T n c w
  refine ⟨mg.picks Z hJ hA hF hG hK code sel mh,T,(large_succ Z hw hn hm hV).mpr
    (large_mono Z hw hn hb ?_),hend⟩
  intro x hx hxb
  refine (hV x hx).mpr (union_step Z hw ad hc hq hem hm hend ?_)
  intro s hs
  obtain ⟨i,hi⟩ := (hW.2 s).mpr hs
  have hiw := hW.1.domain hi
  obtain ⟨B,hB⟩ := hF.2.1 i hiw
  obtain ⟨g',hg⟩ := hG.2.1 i hiw
  obtain ⟨h',hh⟩ := hK.2.1 i hiw
  obtain ⟨a,ha⟩ := hS.2.1 i hiw
  have hit := ((events _ _ _ _ _ ha hB hg hh x).mp (hall x hx hxb i a ha)).2
  obtain ⟨hb,s',U,R,hs',hU,hR,read⟩ := code _ _ hB
  have e := hW.1.2.2 _ _ _ hs' hi
  subst s'
  obtain ⟨v,hv,hnm⟩ := local_union Z hJ hA hz ht hx hiw hU hR read hb mg mh hg hh
    (sel _ _ _ _ hB hg hh).1 hit
  exact ⟨v,U,hU,hv,hnm⟩

#check union_step
#check assemble
#print axioms union_step
#print axioms assemble
end IU.SmallTests.Grouped
