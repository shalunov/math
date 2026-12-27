import IU1772ResolveCoding
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}


namespace Fusion
variable {d h l s Z I B₀ : ZFSet.{u}}

def Indexed (M X : ZFSet.{u}) :=
  X ∈ M ∧ ∃ s ∈ M, Infinite M s ∧ Below M X s

def ImageEq (a b f : ZFSet.{u}) :=
  ∀ y ∈ b, ∃ x ∈ a, pair x y ∈ f

variable (W : Space M)
include W

theorem power_inj (ha : a ∈ M) (hb : b ∈ M) (hx : Pow M a X) (hy : Pow M b Y)
    (h : Below M a b) : Below M X Y := by
  obtain ⟨f,fm,F⟩ := h
  let R := pairSep (fun u v => ImageEq u v f ∧ ∀ x ∈ u, ∃ y ∈ v, pair x y ∈ f) X Y
  have v := two fm ha
  have rm : R ∈ M := relation W hx.1 hy.1 v _
    ((Test.every W Slot.new (Test.someIn W Slot.new.up.up
      (Test.edge W Slot.new Slot.new.up (parameter v 0).up.up.up.up))).and
      (Test.every W Slot.new.up (Test.someIn W Slot.new.up
        (Test.edge W Slot.new.up Slot.new (parameter v 0).up.up.up.up))))
  have read {u v} (m : pair u v ∈ R) (x y) (k : pair x y ∈ f) : x ∈ u ↔ y ∈ v := by
    obtain ⟨_,_,l,r⟩ := rel_pair.mp m
    constructor
    · intro p
      obtain ⟨z,hz,e⟩ := r _ p
      exact (F.1.2 _ (pair_mem_prod.mp (F.1.1 k)).1).unique e k ▸ hz
    intro p
    obtain ⟨z,hz,e⟩ := l _ p
    exact F.2 _ _ _ e k ▸ hz
  refine ⟨_,rm,⟨rel_sub,?_⟩,?_⟩
  · intro u hu
    obtain ⟨um,sub⟩ := (hx.2 _).mp hu
    have pars := two fm um
    obtain ⟨r,rm',er⟩ := select W hb pars
      (Test.someIn W (parameter pars 1) (Test.edge W Slot.new input.up (parameter pars 0).up))
    have l : r ∈ Y := (hy.2 _).mpr ⟨rm',fun x k => ((er x).mp k).1⟩
    have m : pair u r ∈ R := by
      refine rel_pair.mpr ⟨hu,l,fun _ k => ((er _).mp k).2,?_⟩
      intro x k
      obtain ⟨y,e,_⟩ := F.1.2 _ (sub k)
      exact ⟨y,(er y).mpr ⟨(pair_mem_prod.mp (F.1.1 e)).2,x,k,e⟩,e⟩
    refine ⟨r,m,?_⟩
    intro z ez
    apply ZFSet.ext
    intro y
    constructor
    · intro k
      obtain ⟨x,h,e⟩ := (rel_pair.mp ez).2.2.1 _ k
      exact (read m x y e).mp h
    intro k
    obtain ⟨x,h,e⟩ := (rel_pair.mp m).2.2.1 _ k
    exact (read ez x y e).mp h
  intro x y z p q
  apply ZFSet.ext
  intro i
  by_cases r : i ∈ a
  · obtain ⟨j,k,_⟩ := F.1.2 _ r
    exact (read p i j k).trans (read q i j k).symm
  exact iff_of_false (fun k => r (((hx.2 _).mp (rel_pair.mp p).1).2 k))
    (fun k => r (((hx.2 _).mp (rel_pair.mp q).1).2 k))

theorem Indexed.sub (hx : Indexed M X) (ha : a ∈ M) (sub : a ⊆ X) : Indexed M a := by
  obtain ⟨xm,s,sm,inf,w⟩ := hx
  exact ⟨ha,s,sm,inf,restrict_below W ha xm sm sub w⟩

theorem Indexed.power (H : Hyp M D L) (hx : Indexed M X) (hy : Pow M X Y) : Indexed M Y := by
  obtain ⟨xm,s,sm,inf,w⟩ := hx
  obtain ⟨r,rm,nx,b,bm,ps,eq⟩ := H.gch s sm inf
  have p : Pow M s b := by
    refine ⟨bm,fun z => ⟨fun m => ⟨W.down bm m,?_⟩,fun m => (ps z m.1).mpr (fun _ k => m.2 k)⟩⟩
    exact fun _ k => (ps z (W.down bm m)).mp m _ k
  have ir : Infinite M r :=
    ⟨nx.2.1,fun f => inf.2 ⟨inf.1.1,f.2.2 _ nx.1,
      fun _ k => f.2.2 _ (nx.2.1.1.1 _ nx.1 _ k)⟩⟩
  exact ⟨hy.1,r,rm,ir,compose_injections W hy.1 bm rm (power_inj W xm sm hy p w)
    ⟨_,eq.choose_spec.1,eq.choose_spec.2.1⟩⟩

theorem Indexed.product (H : Hyp M D L) (hx : Indexed M X) (hy : Indexed M Y) :
    Indexed M (prod X Y) := by
  obtain ⟨xm,s,sm,ins,l⟩ := hx
  obtain ⟨ym,t,tm,it,r⟩ := hy
  have com : ∃ i ∈ M, Infinite M i ∧ s ⊆ i ∧ t ⊆ i := by
    rcases comparable ins.1.1 it.1.1 with e|e
    · exact ⟨t,tm,it,e,fun _ k => k⟩
    exact ⟨s,sm,ins,fun _ k => k,e⟩
  obtain ⟨i,im,ii,si,ti⟩ := com
  have ci : Indexed M i := ⟨im,i,im,ii,identity_below W im (fun _ e => e)⟩
  obtain ⟨A,hA⟩ := W.power im
  obtain ⟨B,hB⟩ := W.power hA.1
  have cb := Indexed.power W H (Indexed.power W H ci hA) hB
  have sq := W.prod im im
  have cs : Indexed M (prod i i) := by
    refine Indexed.sub W cb sq ?_
    intro p hp
    obtain ⟨x,h1,y,h2,rfl⟩ := mem_prod.mp hp
    have dx := W.down im h1
    have dy := W.down im h2
    refine (hB.2 _).mpr ⟨W.pairing dx dy,?_⟩
    intro v hv
    rcases mem_pair.mp hv with rfl|rfl
    · exact (hA.2 _).mpr ⟨singleton_mem W dx,fun _ m => mem_singleton.mp m ▸ h1⟩
    exact (hA.2 _).mpr ⟨W.double dx dy,fun _ m => (mem_pair.mp m).elim
      (fun e => e.symm ▸ h1) (fun e => e.symm ▸ h2)⟩
  obtain ⟨_,k,km,ik,w⟩ := cs
  have z := W.prod xm ym
  exact ⟨z,k,km,ik,compose_injections W z sq km (times W xm im ym im
    (compose_injections W xm sm im l (identity_below W sm si))
    (compose_injections W ym tm im r (identity_below W tm ti))) w⟩

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
