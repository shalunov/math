import IU892DGroupedFamily

/-! Reassemble the two choice streams in the original budget order.
Every chosen position is valid in the original bank. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.Grouped
open Paste
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q P G R S J' W K g h v C T D' : M}

def Merge (J G g w : M) : Prop :=
  MapTo g w w ∧ ∀ j i k f v, PairAt J j i k → Get G i f → Get f k v → Get g j v

theorem merge (Z : ZF M) (hJ : ListsPairs J w) (hG : Graph G w)
    (hm : ∀ i f, Get G i f → MapTo f w w) : ∃ g, Merge J G g w := by
  obtain ⟨g,hg,he⟩ := Z.makeMap w w (fun e => ∃ i k f,
    PairAt (e (par J)) (e fstV) i k ∧ Get (e (par G)) i f ∧ Get f k (e sndV))
    (by apply D.ex; apply D.ex; apply D.ex
        apply D.conj; apply dPairAt; apply D.conj; apply D.Get; apply D.Get) (by
      intro j hj
      obtain ⟨i,k,hi,hk,hp⟩ := hJ.read hj
      obtain ⟨f,hf⟩ := hG.2.1 _ hi
      obtain ⟨v,hv⟩ := (hm i f hf).total hk
      refine ⟨v,⟨(hm _ _ hf).range hv,i,k,f,hp,hf,hv⟩,?_⟩
      rintro v' ⟨_,i',k',f',hp',hf',hv'⟩
      obtain ⟨rfl,rfl⟩ := hp.unique hp' hJ
      have e := hG.2.2 _ _ _ hf' hf
      subst f'
      exact (hm _ _ hf).single hv' hv)
  change ∀ j v, Get g j v → ∃ i k f, PairAt J j i k ∧ Get G i f ∧ Get f k v at he
  refine ⟨g,hg,fun j i k f v hp hf hv => ?_⟩
  obtain ⟨_,hr,_⟩ := id hp
  obtain ⟨v',hv'⟩ := hg.total (hJ.1.domain hr)
  obtain ⟨i',k',f',hp',hf',e⟩ := he _ _ hv'
  obtain ⟨rfl,rfl⟩ := hp.unique hp' hJ
  have ef := hG.2.2 _ _ _ hf' hf
  subst f'
  exact (hm _ _ hf).single e hv ▸ hv'

theorem Merge.picks (Z : ZF M) (hJ : ListsPairs J w) (hA : BankAt A w)
    (hF : Graph F w) (hG : Graph G w) (hK : Graph K w)
    (code : ∀ i B, Get F i B → Code A J W z t H c w i B)
    (sel : ∀ i B g h, Get F i B → Get G i g → Get K i h → Selected P n B g h c w)
    (mg : Merge J G g w) (mh : Merge J K h w) : Picks A g h w := by
  refine ⟨mg.1,mh.1,fun j l v hgl hhv => ?_⟩
  obtain ⟨i,k,hi,hk,hp⟩ := hJ.read (mg.1.1.domain hgl)
  obtain ⟨B,hB⟩ := hF.2.1 _ hi
  obtain ⟨g',hg⟩ := hG.2.1 _ hi
  obtain ⟨h',hh⟩ := hK.2.1 _ hi
  obtain ⟨hb,_,_,R,_,_,hR,read⟩ := code _ _ hB
  have pk := read.picks (hR.bank Z hJ hA hi) hb (sel _ _ _ _ hB hg hh).1
  obtain ⟨l',hl⟩ := pk.1.total hk
  obtain ⟨v',hv⟩ := pk.2.1.total hk
  have el := mg.1.single (mg.2 _ _ _ _ _ hp hg hl) hgl
  have ev := mh.1.single (mh.2 _ _ _ _ _ hp hh hv) hhv
  subst l' v'
  obtain ⟨s,E,⟨f,hf,hs⟩,he⟩ := pk.2.2 _ _ _ hl hv
  exact ⟨s,E,⟨f,hR.from_global hA hJ hp hf,hs⟩,he⟩

/-- A hit from the selected transformed bank gives a nonmeager
subset of the original selected union inside this cylinder. -/
theorem local_union (Z : ZF M) (hJ : ListsPairs J w) (hA : BankAt A w)
    (hz : EmptySet z) (ht : Avoid.ChildTable t n c) (hx : MapTo x n c)
    (hi : i ∈ₘ w) (hU : Cylinder U s c) (hR : Slice R A J i w)
    (read : ReadBank R B z t z U H c w) (hB : BankAt B w)
    (mg : Merge J G g w) (mh : Merge J K h w) {g' h' : M}
    (hg : Get G i g') (hh : Get K i h') (pk : Picks B g' h' w)
    (hit : ChosenAt B g' h' x w) :
    ∃ b, (∀ y, y ∈ₘ b → y ∈ₘ U ∧ ∃ r, Child r x n y c ∧ ChosenAt A g h r w) ∧
      ¬ MeagerIn b c w := by
  obtain ⟨k,l,v,hk,hgl,hhv,m,a,hm,ha,hxa⟩ := hit
  obtain ⟨j,hp⟩ := hJ.hit Z hi hk
  obtain ⟨_,hp',_⟩ := id hp
  obtain ⟨d,E,hd,he⟩ := (read.picks (hR.bank Z hJ hA hi) hB pk).2.2 _ _ _ hgl hhv
  have acc := read.at_position ⟨d,hd,he⟩ ⟨m,hm,ha⟩
  obtain ⟨b,hb,hn⟩ := ((acc x).mp hxa).2
  refine ⟨b,fun y hy => ?_,hn⟩
  obtain ⟨hyU,r,hr,hre⟩ := (Avoid.child_section ht hx hz hU hb y).mp hy
  obtain ⟨f,hf,hfd⟩ := hd
  exact ⟨hyU,r,hr,j,l,v,hJ.1.domain hp',mg.2 _ _ _ _ _ hp hg hgl,
    mh.2 _ _ _ _ _ hp hh hhv,d,E,⟨f,hR.from_global hA hJ hp hf,hfd⟩,he,hre⟩

#check Merge.picks
#check local_union
#print axioms merge
#print axioms Merge.picks
#print axioms local_union
end IU.SmallTests.Grouped
