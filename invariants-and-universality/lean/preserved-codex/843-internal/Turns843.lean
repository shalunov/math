import Slots843
import IU844Segments
open IU844
noncomputable section
namespace IU843FO
universe u
variable {V : Type u} [L.Structure V] {z w D l a b i p s x y t : V}
attribute [local instance] donorStructure
open IU842 (G fn play hist seq lag sub)
set_option maxHeartbeats 1500000
set_option maxRecDepth 3800
variable (Lk : Bridge z w) (hd : DoubleRun w D)
include Lk hd

theorem slot_exists (l : V) (ni : i ∈ᵐ w) : ∃ j, Slot z D l i j := by
  obtain ⟨k,ik⟩ := hd.1.1.total ni
  by_cases e : l = z
  · exact ⟨k,k,ik,.inl ⟨e,rfl⟩⟩
  obtain ⟨j,hj,_⟩ := Lk.hw.1.2 k (hd.1.2 _ _ ni ik)
  exact ⟨j,k,ik,.inr ⟨e,hj⟩⟩

theorem slot_unique (i j k l : V) (a : Slot z D l i j) (b : Slot z D l i k) : j = k := by
  obtain ⟨m,im,mj⟩ := a
  obtain ⟨n,inx,nk⟩ := b
  obtain rfl := hd.1.1.unique im inx
  exact Lk.donor.lagUnique mj nk

omit hd in
theorem half_at {j v : V} (_hp : play w p) (ha : play w a)
    (pa : Half z D l p a) (ij : Slot z D l i j)
    (dd : play w D) : G p j v ↔ G a i v := by
  refine ⟨fun h => (pa _ _).mpr ⟨_,ij,h⟩,?_⟩
  intro u
  obtain ⟨k,⟨n,dn,nk⟩,kv⟩ := (pa _ _).mp u
  obtain ⟨m,dm,mj⟩ := ij
  obtain rfl := dd.unique dn dm (ha.typed u).1
  obtain rfl := Lk.donor.lagUnique nk mj
  exact kv

theorem half_segment {h j k : V} (_hp : play w p) (ha : play w a)
    (pa : Half z D l p a) (mh : IU844.Maps h j w) (ph : PrefixEq h p j)
    (sb : seq w k b) (ba : sub b a)
    (ok : ∀ n v, Slot z D l n v → (v ∈ᵐ j ↔ n ∈ᵐ k)) :
    Half z D l h b := by
  have dd : play w D := seq_maps.mpr hd.1
  intro n u
  rw [show G b n u ↔ n ∈ᵐ k ∧ G a n u from seq_sub sb ha ba n u]
  constructor
  · rintro ⟨nk,au⟩
    obtain ⟨v,sv⟩ := slot_exists Lk hd l ((ha.typed au).1)
    exact ⟨v,sv,(ph _ ((ok _ _ sv).mpr nk) _).mpr ((half_at Lk _hp ha pa sv dd).mpr au)⟩
  · rintro ⟨v,sv,vu⟩
    have h' := mh.1.domain vu
    exact ⟨(ok _ _ sv).mp h',(pa n u).mpr ⟨v,sv,(ph v h' u).mp vu⟩⟩

omit hd in
theorem history_policy (ft : fn t (hist w) (IU842.N w)) (l : V) :
    ∃ s H, Histories w H ∧ IU844.Maps s H w ∧
      ∀ h a v, hist w h → Half z D l h a → G t a v → G s h v := by
  obtain ⟨s,fs,hs⟩ := half_policy Lk.donor ft D l
  obtain ⟨H,hh⟩ := Lk.zf.histories Lk.hw
  refine ⟨s,H,hh,fromFn fs ?_ (fun _ => Iff.rfl),hs⟩
  intro x
  exact (hh x).trans (exists_congr fun _ => and_congr_right fun _ => seq_maps.symm)

theorem ad844 (ad : IU842.AD w) : AD w := by
  intro A _
  let Z := Lk.donor
  have dd : play w D := seq_maps.mpr hd.1
  have slots (i) (ni : IU842.N w i) : ∃ n l, Slot z D l n i := by
    rcases hd.parity Lk.zf Lk.hw ni with ⟨n,ni'⟩|⟨n,j,nj,sj⟩
    · exact ⟨n,z,i,ni',.inl ⟨rfl,rfl⟩⟩
    exact ⟨n,w,j,nj,.inr ⟨Z.wne,sj⟩⟩
  obtain ⟨W,r,ww⟩ := joined_payoff Z A D slots (slot_unique Lk hd)
  rcases ad W r with ⟨t,ft,win⟩|⟨t,ft,win⟩
  · obtain ⟨s,H,hh,ms,act⟩ := history_policy Lk ft w
    refine .inl ⟨s,⟨H,hh,ms⟩,?_⟩
    intro p mp fol
    have pp := seq_maps.mpr mp
    obtain ⟨x,px,hx⟩ := half_play Z dd pp z
    obtain ⟨y,py,hy⟩ := half_play Z dd pp w
    apply iff_of_true _ trivial
    apply (ww x y p px py pp hx hy).mp
    apply win x y px py
    intro i ni
    obtain ⟨j,ij⟩ := hd.1.1.total ni
    have nj := hd.1.2 _ _ ni ij
    obtain ⟨h,mh,hp⟩ := Lk.zf.initial mp (Lk.zf.natSub Lk.hw nj)
    obtain ⟨b,⟨sb,by'⟩,_⟩ := Z.restrictSeq y py ni
    have hb := half_segment Lk hd pp py hy mh hp sb by' (by
      rintro n v ⟨m,nm,mv⟩
      exact hd.odd_lt Lk.zf Lk.hw nm ij (mv.resolve_left fun e => Z.wne e.1).2)
    obtain ⟨u,bu⟩ := ft.val ⟨i,ni,sb⟩
    have su := act h b u ⟨j,nj,seq_maps.mpr mh⟩ hb bu
    exact ⟨b,u,sb,by',bu,(hx i u).mpr ⟨j,⟨j,ij,.inl ⟨rfl,rfl⟩⟩,
      fol j nj (iff_of_true (hd.even Lk.zf Lk.hw ij) trivial) h mh hp u su⟩⟩
  · obtain ⟨s,H,hh,ms,act⟩ := history_policy Lk ft z
    refine .inr ⟨s,⟨H,hh,ms⟩,?_⟩
    intro p mp fol
    have pp := seq_maps.mpr mp
    obtain ⟨x,px,hx⟩ := half_play Z dd pp z
    obtain ⟨y,py,hy⟩ := half_play Z dd pp w
    apply iff_of_false _ id
    intro ap
    apply win x y px py _ ((ww x y p px py pp hx hy).mpr ap)
    intro i ni
    obtain ⟨k,sk,nk⟩ := Lk.hw.1.2 i ni
    obtain ⟨j,ij⟩ := hd.1.1.total ni
    obtain ⟨r,sr,nr⟩ := Lk.hw.1.2 j (hd.1.2 _ _ ni ij)
    obtain ⟨h,mh,hp⟩ := Lk.zf.initial mp (Lk.zf.natSub Lk.hw nr)
    obtain ⟨b,⟨sb,bx⟩,_⟩ := Z.restrictSeq x px nk
    have hb := half_segment Lk hd pp px hx mh hp sb bx (by
      rintro n v ⟨m,nm,mv⟩
      obtain rfl := (mv.resolve_right fun e => e.1 rfl).2
      exact hd.next_even Lk.zf Lk.hw nm ij sr sk)
    obtain ⟨u,bu⟩ := ft.val ⟨k,nk,sb⟩
    have su := act h b u ⟨r,nr,seq_maps.mpr mh⟩ hb bu
    exact ⟨k,b,u,sk,sb,bx,bu,(hy i u).mpr ⟨r,⟨j,ij,.inr ⟨Z.wne,sr⟩⟩,
      fol r nr (iff_of_false (hd.odd Lk.zf Lk.hw ij sr) id) h mh hp u su⟩⟩
end IU843FO
