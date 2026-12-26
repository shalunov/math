import IU892MeasureFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)

theorem merged_picks (Z : ZF X) (hJ : ListsPairs J w) (hA : BankAt A w)
    (hF : Graph F w) (hG : Graph G w) (hK : Graph K w)
    (code : ∀ i V, Get F i V → ReadGroup A J W mu n H c w i V)
    (sel : ∀ i V g h, Get F i V → Get G i g → Get K i h → Selected P n V g h c w)
    (mg : Merge J G g w) (mh : Merge J K h w) : Picks A g h w := by
  refine ⟨mg.1,mh.1,fun j l v hgl hhv => ?_⟩
  obtain ⟨i,k,hi,hk,hp⟩ := hJ.read (mg.1.1.domain hgl)
  obtain ⟨V,p⟩ := hF.2.1 _ hi
  obtain ⟨g',u⟩ := hG.2.1 _ hi
  obtain ⟨h',t⟩ := hK.2.1 _ hi
  obtain ⟨_,R,_,_,hs,q⟩ := code _ _ p
  have picks := cheap_pick (hs.bank Z hJ hA hi) q (sel _ _ _ _ p u t).1
  obtain ⟨l',y⟩ := picks.1.total hk
  obtain ⟨v',z⟩ := picks.2.1.total hk
  obtain rfl := mg.1.single (mg.2 _ _ _ _ _ hp u y) hgl
  obtain rfl := mh.1.single (mh.2 _ _ _ _ _ hp t z) hhv
  obtain ⟨s,E,⟨f,l,o⟩,m⟩ := picks.2.2 _ _ _ y z
  exact ⟨s,E,⟨f,hs.from_global hA hJ hp l,o⟩,m⟩

theorem local_cheap (Z : ZF X) {g' h' : X} (hJ : ListsPairs J w) (hA : BankAt A w)
    (iw : i ∈ₘ w) (hs : Slice R A J i w) (q : CheapBank R V mu n c w d H)
    (mg : Merge J G g w) (mh : Merge J K h w)
    (u : Get G i g') (t : Get K i h') (hit : ChosenAt V g' h' x w) :
    ∃ b, BorelSet b c w ∧ Budget mu b d ∧
      ∀ y, y ∈ₘ c → ¬ y ∈ₘ b → ∃ r, Child r x n y c ∧ ChosenAt A g h r w := by
  obtain ⟨k,l,v,kw,e,r,Y,a,o,m,xa⟩ := hit
  obtain ⟨j,p⟩ := hJ.hit Z iw kw
  obtain ⟨_,bj,_⟩ := id p
  obtain ⟨s,⟨f,y,j'⟩,_,gs,gt,ev⟩ := cheap_read (hs.bank Z hJ hA iw) q o
  obtain ⟨E,tv⟩ := gs.2.1 _ (gt.domain m)
  obtain ⟨_,b,bb,bd,g'⟩ := (ev _ _ _ tv m x).mp xa
  refine ⟨b,bb,bd,?_⟩
  intro z zc zb
  obtain ⟨a,ca,l'⟩ := g' z zc zb
  exact ⟨a,ca,j,l,v,hJ.1.domain bj,mg.2 _ _ _ _ _ p u e,mh.2 _ _ _ _ _ p t r,
    s,E,⟨f,hs.from_global hA hJ p y,j'⟩,tv,l'⟩

include hm in
theorem measure_union_step (last : Get P n mu) (sm : Succ m n)
    (hT : ∀ r, MapTo r m c → (r ∈ₘ T ↔ ChosenAt A g h r w))
    (hits : ∀ i : N B, ∃ b, BorelSet b c w ∧ Budget mu b (pow i).v ∧
      ∀ y, y ∈ₘ c → ¬ y ∈ₘ b → ∃ r, Child r x n y c ∧ ChosenAt A g h r w) :
    Step P T x n c w := by
  obtain ⟨a,q⟩ := Z.miss T x n c
  refine ⟨mu,a,last,q,.inr ⟨prob_tag Z hw hm,fun _ v => ((q _).mp v).1,?_⟩⟩
  intro i iw _
  let j : N B := ⟨i,iw⟩
  obtain ⟨b,bb,bd,v⟩ := hits j
  refine ⟨b,_,bb,?_,one_spec Z hw,?_⟩
  · intro y ya
    obtain ⟨yc,l⟩ := (q _).mp ya
    by_contra yb
    obtain ⟨r,hr,read⟩ := v y yc yb
    obtain ⟨k,s,g,_⟩ := id hr
    obtain rfl := BM.succ_eq Z s sm
    exact l ⟨r,hr,(hT _ g).mpr read⟩
  rintro ⟨r,e,u⟩
  obtain ⟨_,_,_,k,_⟩ := hm
  exact bd _ (one_spec Z hw) ⟨r,e,(k _ _ e).2.1 _ _ _ _ (rat Z hw 1 _ (pow_pos j)) u
    (rat_one Z hw j)⟩

#print axioms measure_union_step
end IU892Transfer
