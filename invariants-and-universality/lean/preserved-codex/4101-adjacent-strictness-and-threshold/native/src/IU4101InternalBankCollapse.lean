import IU4101InternalTypedCollapse
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

theorem typed_marked_range_dense (H : ZF V) {w A T p x b : V}
    (hw : omega w) (pt : TypedPartial w A T p) (xa : x ∈ A)
    (bm : maps b w A) (bt : ∀ i y, val b i y → val T i y)
    (marked : V → Prop)
    (available : ∀ k : V, k ∈ w → ∃ n : V, n ∈ w ∧ le k n ∧ marked n ∧ val T n x) :
    ∃ q, TypedPartial w A T q ∧ sub p q ∧ ∃ n, n ∈ w ∧ marked n ∧ val q n x := by
  obtain ⟨⟨k,kw,pm⟩,pt'⟩ := pt
  have ow := omegaOrd H hw
  obtain ⟨n,nw,kn,mn,tx⟩ := available k kw
  obtain ⟨r,rm,pr,rt⟩ := typedExtend H pm pt' (subOfLe (ordMember ow nw) kn) (ow.1 n nw) bm bt
  obtain ⟨j,jw,s⟩ := hw.1.2 n nw
  obtain ⟨q,hq⟩ := appendExists H r n x
  obtain ⟨qm,rq,qt⟩ := typedAppend H rm rt s xa tx hq
  obtain ⟨z,zq⟩ := pairExists H n x
  exact ⟨q,⟨⟨j,jw,qm⟩,qt⟩,fun y hy => rq y (pr y hy),n,nw,mn,
    ⟨z,(hq z).mpr (.inr zq),zq⟩⟩

def SlotRead (g h w B f : V) : Prop :=
  maps f w B ∧ ∀ n x : V, val f n x ↔ ∃ i : V, val h n i ∧ val g i x

def slotReadF (g h w B f : Nat) : IU4102.F :=
  both (mapsF f w B) (.all (.all (iffF (valF (f+2) 1 0)
    (ex (both (valF (h+3) 2 0) (valF (g+3) 0 1))))))

theorem slotReadS (s : Nat → V) (g h w B f : Nat) :
    sat (slotReadF g h w B f) s ↔ SlotRead (s g) (s h) (s w) (s B) (s f) := by
  simp only [slotReadF,SlotRead,andS,mapsS,sat,iffS,exS,valS,push]

theorem slot_read_graph (H : ZF V) {w A B g h : V}
    (gm : maps g w A) (hm : maps h w w)
    (tag : ∀ n i x : V, val h n i → val g i x → x ∈ B) :
    ∃ f : V, SlotRead g h w B f := by
  obtain ⟨f,fm,read⟩ := makeGraph (A := el w) (B := el B) H ⟨w,fun _ => Iff.rfl⟩
    (fun n x => ∃ i, val h n i ∧ val g i x)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (valF 5 0 1)))))
    (push h fun _ => g)
    (by intros; simp only [exS,andS,pairS,valS,push])
    (fun n x _ ⟨i,ni,ix⟩ => tag n i x ni ix) (by
      intro n nw
      obtain ⟨i,ni⟩ := total hm nw
      obtain ⟨x,ix⟩ := total gm (typed hm ni).2
      refine ⟨x,fun y => ⟨?_,fun e => ⟨i,ni,e.symm ▸ ix⟩⟩⟩
      rintro ⟨j,nj,jy⟩
      have e := unique hm nj ni
      subst j
      exact unique gm jy ix)
  exact ⟨f,fm,fun n x => (read n x).trans ⟨And.right,fun e =>
    ⟨(typed hm e.choose_spec.1).1,e⟩⟩⟩

def BankRead (g w I Banks Slots F : V) : Prop :=
  fam F (el I) ∧ ∀ i f : V, val F i f ↔ i ∈ I ∧ ∃ B h : V, val Banks i B ∧
    val Slots i h ∧ SlotRead g h w B f

theorem slot_bank_table (H : ZF V) {w I A Banks Slots g : V}
    (gm : maps g w A) (banks : fam Banks (el I))
    (slots : graph Slots (el I) (fun h => maps h w w))
    (tag : ∀ i B h n k x : V, val Banks i B → val Slots i h →
      val h n k → val g k x → x ∈ B) :
    ∃ F : V, BankRead g w I Banks Slots F := by
  obtain ⟨F,ff,read⟩ := makeGraph (A := el I) (B := fun _ => True) H ⟨I,fun _ => Iff.rfl⟩
    (fun i f => ∃ B h : V, val Banks i B ∧ val Slots i h ∧ SlotRead g h w B f)
    (ex (both (pairF 1 2 0) (ex (ex (both (valF 5 4 1)
      (both (valF 6 4 0) (slotReadF 7 0 8 1 2)))))))
    (push Banks (push Slots (push g fun _ => w)))
    (by intros; simp only [exS,andS,pairS,valS,slotReadS,push])
    (fun _ _ _ _ => trivial) (by
      intro i ii
      obtain ⟨B,iB⟩ := total banks ii
      obtain ⟨h,ih⟩ := total slots ii
      obtain ⟨f,hf⟩ := slot_read_graph H gm (typed slots ih).2
        (fun n k x nk kx => tag i B h n k x iB ih nk kx)
      refine ⟨f,fun j => ⟨?_,fun e => ⟨B,h,iB,ih,e.symm ▸ hf⟩⟩⟩
      rintro ⟨B',h',iB',ih',hj⟩
      have e := unique banks iB' iB
      have e' := unique slots ih' ih
      subst B'
      subst h'
      exact graphValUnique H hj.1 hf.1 fun n x => (hj.2 n x).trans (hf.2 n x).symm)
  exact ⟨F,ff,read⟩

theorem bank_read_onto {g w I Banks Slots F i f B h : V}
    (read : BankRead g w I Banks Slots F) (bf : fam Banks (el I)) (sf : fam Slots (el I))
    (fv : val F i f) (bv : val Banks i B) (hv : val Slots i h)
    (hits : ∀ x : V, x ∈ B → ∃ n k : V, val h n k ∧ val g k x) :
    maps f w B ∧ ∀ x : V, x ∈ B → ∃ n : V, val f n x := by
  obtain ⟨_,B',j',b',hv',fr⟩ := (read.2 i f).mp fv
  have be := unique bf b' bv
  have se := unique sf hv' hv
  subst B'
  subst j'
  exact ⟨fr.1,fun x xb => by
    obtain ⟨n,k,hn,kg⟩ := hits x xb
    exact ⟨n,(fr.2 n x).mpr ⟨k,hn,kg⟩⟩⟩


theorem slot_range_dense (H : ZF V) {w A T P G h x fallback : V}
    (hw : omega w) (xa : x ∈ A)
    (carrier : ∀ p : V, p ∈ P ↔ TypedPartial w A T p)
    (ord : ∀ q p : V, IU4101CodedForce.Below G q p ↔ q ∈ P ∧ p ∈ P ∧ sub p q)
    (bm : maps fallback w A) (bt : ∀ i y, val fallback i y → val T i y)
    (cofinal : ∀ k : V, k ∈ w → ∃ n : V, n ∈ w ∧ le k n ∧
      (∃ j : V, val h j n) ∧ val T n x) :
    ∃ D : V, IU4101CodedForce.Dense P G D ∧ ∀ q : V, q ∈ D ↔ q ∈ P ∧
      ∃ j n : V, val h j n ∧ val q n x := by
  obtain ⟨D,read⟩ := sep H P (fun q => ∃ j n : V, val h j n ∧ val q n x)
    (ex (ex (both (valF 3 1 0) (valF 2 0 4)))) (push h fun _ => x)
    (by intros; simp only [exS,andS,valS,push])
  refine ⟨D,?_,read⟩
  intro p pp
  obtain ⟨q,qleg,qp,n,_,⟨j,jh⟩,qx⟩ :=
    typed_marked_range_dense H hw ((carrier p).mp pp) xa bm bt
      (fun n' => ∃ j' : V, val h j' n') cofinal
  have qq := (carrier q).mpr qleg
  exact ⟨q,qq,(ord q p).mpr ⟨qq,pp,qp⟩,(read q).mpr ⟨qq,j,n,jh,qx⟩⟩

end IU4101InternalCollapse
