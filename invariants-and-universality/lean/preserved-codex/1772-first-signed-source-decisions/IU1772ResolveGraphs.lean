import IU1772ResolveLocks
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

theorem first_indices (W : Space M) (H : Hyp M D L)
    (hn : n ∈ M) (ht : Indexed M t) (hy : Pow M (prod t t) Y) :
    Indexed M (firstOrder W hn ht.1 hy).carrier := by
  obtain ⟨X,hx⟩ := W.power ht.1
  have cx := Indexed.power W H ht hx
  have cy := Indexed.power W H (Indexed.product W H ht ht) hy
  refine Indexed.sub W (Indexed.product W H cx cy) (firstOrder W hn ht.1 hy).carrier_mem ?_
  intro p hp
  obtain ⟨a,h,f,m,rfl,_⟩ := mem_pairSep.mp hp
  obtain ⟨sub,k,_⟩ := short_iff.mp h
  exact pair_mem_prod.mpr ⟨(hx.2 _).mpr ⟨k,sub⟩,m⟩

theorem closed_first (W : Space M) (H : Hyp M D L)
    (hn : Indexed M n) (reg : Regular M n) (ht : Indexed M t) (hy : Pow M (prod t t) Y) :
    ClosedAt (firstOrder W hn.1 ht.1 hy) n := by
  intro I hi v enc cmp
  have m := W.down hn.1 hi
  have sum : Summable M I n := fun {_ _} hu hr => regular_sum W H hn reg hu hr hi
  have all (i) : ∃ a f, (v i).val = pair a f ∧ pair a f ∈ first M n t Y := by
    obtain ⟨a,h,f,k,eq,g⟩ := mem_pairSep.mp (v i).property
    exact ⟨a,f,eq,rel_pair.mpr ⟨h,k,g⟩⟩
  choose a f mem using all
  have data (i) := (first_iff hy).mp (mem i).2
  have sa (i) := (data i).1
  have am (i) := (data i).2.1
  have fm (i) := (data i).2.2.2.1
  have gr (i) := (data i).2.2.2.2
  have sf (i) : f i ⊆ prod t t := by
    intro z hz
    obtain ⟨x,hx,y,hy',rfl⟩ := mem_prod.mp ((gr i).1 hz)
    exact pair_mem_prod.mpr ⟨sa i hx,sa i hy'⟩
  have m' : Encoded M (fun i => pair (a i) (f i)) := (funext (fun i => (mem i).1)) ▸ enc
  obtain ⟨X,hx⟩ := W.power ht.1
  obtain ⟨ca,cf⟩ := unpack W m hx.1 hy.1
    (fun i => (hx.2 _).mpr ⟨am i,sa i⟩) (fun i => (hy.2 _).mpr ⟨fm i,sf i⟩) m'
  obtain ⟨b,bm,mb⟩ := Encoded.merge W m ht.1 ca sa
  obtain ⟨g,gm,mg⟩ := Encoded.merge W m (W.prod ht.1 ht.1) cf sf
  have ab (i) : a i ⊆ b := fun _ k => (mb _).mpr ⟨i,k⟩
  have fg (i) : f i ⊆ g := fun _ k => (mg _).mpr ⟨i,k⟩
  have sub : b ⊆ t := by
    intro z hz
    obtain ⟨i,k⟩ := (mb _).mp hz
    exact sa i k
  have sm := Merged.small W m ht sum ca sa (fun i => (data i).2.2.1) mb
  have bg : pair b g ∈ first M n t Y := by
    refine (first_iff hy).mpr ⟨sub,bm,sm,gm,?_,?_,?_⟩
    · intro z hz
      obtain ⟨i,k⟩ := (mg _).mp hz
      obtain ⟨x,h,y,l,rfl⟩ := mem_prod.mp ((gr i).1 k)
      exact pair_mem_prod.mpr ⟨ab i h,ab i l⟩
    · intro z hz
      obtain ⟨i,k⟩ := (mb _).mp hz
      exact fg i ((gr i).2.1 _ k)
    intro x _ y _ k
    obtain ⟨i,l⟩ := (mg _).mp k
    obtain ⟨h,u⟩ := pair_mem_prod.mp ((gr i).1 l)
    exact fg i ((gr i).2.2 _ h _ u l)
  have stronger {i j} (l : (firstOrder W hn.1 ht.1 hy).le (v i) (v j)) :
      Induced (a i) (f i) (a j) (f j) := by
    unfold InternalForcing.le at l
    rw [(mem i).1,(mem j).1] at l
    exact (cmp_iff (am i) (fm i) (am j) (fm j)).mp (rel_pair.mp l).2.2
  refine ⟨⟨_,bg⟩,?_⟩
  intro i
  unfold InternalForcing.le
  rw [(mem i).1]
  refine rel_pair.mpr ⟨bg,(mem i).2,(cmp_iff bm gm (am i) (fm i)).mpr ⟨ab i,?_⟩⟩
  intro x h y l
  refine ⟨?_,fun k => fg i k⟩
  intro k
  obtain ⟨j,jk⟩ := (mg _).mp k
  rcases cmp i j with c|c
  · obtain ⟨u,w⟩ := pair_mem_prod.mp ((gr j).1 jk)
    exact ((stronger c).2 _ u _ w).mpr jk
  exact ((stronger c).2 _ h _ l).mp jk

end Fusion

end MixedBV.Ground.Relative.Native.Signed
end
