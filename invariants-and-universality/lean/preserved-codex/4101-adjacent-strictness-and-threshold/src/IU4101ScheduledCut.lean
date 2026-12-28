import IU4101InternalScheduledBanks
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4101CodedForce
universe u
variable {V : Type u} [Membership V V]

theorem count_cut (H : ZF V) {a I w : V} (ia : sub I a)
    (count : emb (el a) (el w)) : emb (el I) (el w) := by
  obtain ⟨e,eg,inj⟩ := count
  obtain ⟨f,g,read⟩ := makeGraph (A := el I) (B := el w) H ⟨I,fun _ => Iff.rfl⟩
    (val e) (ex (both (pairF 1 2 0) (valF 3 2 0))) (fun _ => e)
    (by intros; simp only [exS,andS,pairS,valS,push])
    (fun _ _ _ h => (typed eg h).2) (fun i h => eg.2 i (ia i h))
  exact ⟨f,g,fun i j x h k => inj i j x ((read i x).mp h).2 ((read j x).mp k).2⟩

structure CutSlots (w I Slots : V) : Prop where
  slots : graph Slots (el I) (fun h => maps h w w)
  cofinal : ∀ i h k, val Slots i h → k ∈ w →
    ∃ j n, j ∈ w ∧ val h j n ∧ n ∈ w ∧ le k n
  disjoint : ∀ i j h h' k l n, val Slots i h → val Slots j h' →
    val h k n → val h' l n → i = j ∧ k = l

theorem CutSlots.family {w I Slots : V} (s : CutSlots w I Slots) : fam Slots (el I) := by
  refine ⟨?_,s.slots.2⟩
  intro p hp
  obtain ⟨i,h,ii,_,ph⟩ := s.slots.1 p hp
  exact ⟨i,h,ii,trivial,ph⟩

section Model
open IU823FO
attribute [local instance] IU4101Fusion.instMem
variable {M : Model.{u}}

theorem cut_slots {a I : M.obj} (H : ZF M.obj)
    (ia : sub I a) (count : emb (el a) (el M.omega)) :
    ∃ Slots, CutSlots M.omega I Slots := by
  obtain ⟨_,Slots,hg,_,cof,disj⟩ := actual_rank_slots I (count_cut H ia count)
  refine ⟨Slots,hg,?_,disj⟩
  intro i h k ih kw
  obtain ⟨j,n,jw,jn,kn⟩ := cof i h k ih kw
  exact ⟨j,n,jw,jn,(typed (typed hg ih).2 jn).2,kn⟩
end Model

def CutCollapse (w U Slots d B T P G : V) : Prop :=
  (∀ n x : V, val T n x ↔ n ∈ w ∧ BankAllowed B Slots d n x) ∧
  (∀ p : V, p ∈ P ↔ TypedPartial w U T p) ∧
  (∀ p q : V, Below G p q ↔ p ∈ P ∧ q ∈ P ∧ sub q p)

def cutCollapseF (w U Slots d B T P G : Nat) : F :=
  both (.all (.all (iffF (valF (T+2) 1 0)
    (both (.mem 1 (w+2)) (bankAllowedF (B+2) (Slots+2) (d+2) 1 0)))))
    (both (.all (iffF (.mem 0 (P+1)) (typedPartialF (w+1) (U+1) (T+1) 0)))
      (.all (.all (iffF (valF (G+2) 1 0) (both (.mem 1 (P+2))
        (both (.mem 0 (P+2)) (subF 0 1)))))))

theorem cutCollapseS (s : Nat → V) (w U Slots d B T P G : Nat) :
    sat (cutCollapseF w U Slots d B T P G) s ↔
      CutCollapse (s w) (s U) (s Slots) (s d) (s B) (s T) (s P) (s G) := by
  simp only [cutCollapseF,CutCollapse,Below,andS,iffS,sat,valS,bankAllowedS,
    typedPartialS,subS,push]

variable {w I U Slots d B T P G : V}

theorem CutCollapse.frame (h : CutCollapse w U Slots d B T P G) : Frame P G := by
  refine ⟨fun p hp => (h.2.2 p p).mpr ⟨hp,hp,fun _ t => t⟩,?_⟩
  intro r q p hr _ hp rq qp
  exact (h.2.2 r p).mpr ⟨hr,hp,fun x t =>
    ((h.2.2 r q).mp rq).2.2 x (((h.2.2 q p).mp qp).2.2 x t)⟩

theorem CutCollapse.start (h : CutCollapse w U Slots d B T P G)
    (hw : omega w) : ∃ p : V, p ∈ P := by
  obtain ⟨z,zw,hz⟩ := hw.1.1
  exact ⟨z,(h.2.1 z).mpr ⟨⟨z,zw,fun p hp => (hz p hp).elim,fun i hi => (hz i hi).elim⟩,
    fun i x hx => (hz _ hx.choose_spec.1).elim⟩⟩

theorem cut_collapse (H : ZF V) (ac : IU4101.ChoiceInside V)
    (hw : omega w) (s : CutSlots w I Slots) (du : d ∈ U)
    (bs : fam B (el I)) (cover : ∀ i C : V, val B i C → sub C U)
    (live : ∀ i C : V, val B i C → ¬ void C) :
    ∃ T P G : V, CutCollapse w U Slots d B T P G ∧
      (∃ f, maps f w U ∧ ∀ n x, val f n x → val T n x) ∧
      ∀ i h C x, val Slots i h → val B i C → x ∈ C →
        ∀ p, p ∈ P → ∃ q, q ∈ P ∧ Below G q p ∧ ∃ j n, val h j n ∧ val q n x := by
  obtain ⟨T,f,P,G,read,fm,ft,pp,gg,_,dense⟩ :=
    scheduled_bank_forcing H ac hw du bs s.family cover live s.cofinal s.disjoint
  refine ⟨T,P,G,⟨read,pp,gg⟩,⟨f,fm,ft⟩,?_⟩
  intro i h C x ih ic xc p hp
  obtain ⟨D,denseD,exactD⟩ := dense i h C x ih ic xc
  obtain ⟨q,hq,below,qd⟩ := denseD p hp
  exact ⟨q,hq,below,((exactD q).mp qd).2⟩

#print axioms cut_slots
#print axioms cut_collapse
end IU4101InternalCollapse
