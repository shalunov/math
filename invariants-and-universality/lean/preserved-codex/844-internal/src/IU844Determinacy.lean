import IU844DecodeAD
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000

namespace Bridge
variable (Lk : Bridge z w)
include Lk

theorem ad (det : AD w) : IU842.AD w := by
  apply Lk.donor.AD_iff_fullAD.mpr
  intro A _
  obtain ⟨D,hd⟩ := Lk.zf.doubleRun Lk.hw
  obtain ⟨B,sub,pay⟩ := Lk.payoff D A
  rcases det B sub with ⟨s,⟨H,hh,ms⟩,win⟩|⟨s,⟨H,hh,ms⟩,win⟩
  · obtain ⟨t,mt,read⟩ := Lk.strategy z ms hh D
    refine .inl ⟨t,mt,?_⟩
    intro x y px py leg
    have mx := seq_maps.mp px
    have my := seq_maps.mp py
    obtain ⟨p,mp,wp⟩ := hd.weave Lk.zf Lk.hw mx my
    refine (pay x y p mx my mp wp hd).1 ((win p mp ?_).2 trivial)
    intro i iw turn h mh hp v sv
    rcases hd.parity Lk.zf Lk.hw iw with ⟨n,dn⟩|⟨n,j,dn,sj⟩
    · have nw := hd.1.1.domain dn
      obtain ⟨j,a,b,q,u,lag,sa,ax,sb,by',o,tu,xu⟩ := leg n nw
      obtain rfl := (lag.resolve_right (fun a => a.1 rfl)).2
      have wh := wp.segment px py sa sb ax by'
        (fun _ _ dm => hd.even_lt Lk.zf Lk.hw dm dn)
        (fun _ _ _ dm sk => hd.odd_lt Lk.zf Lk.hw dm dn sk) mh hp
      have tv := read a b q h v o ⟨n,n,a,b,nw,.inl ⟨rfl,rfl⟩,sa,sb,o⟩
        ((hh h).2 ⟨i,iw,mh⟩) (.inl ⟨rfl,wh⟩) sv
      obtain rfl := mt.unique tu tv (mt.typed tu).1
      exact (wp i _).2 (.inl ⟨n,dn,xu⟩)
    · exact absurd (turn.2 trivial) (hd.odd Lk.zf Lk.hw dn sj)
  · obtain ⟨t,mt,read⟩ := Lk.strategy w ms hh D
    refine .inr ⟨t,mt,?_⟩
    intro x y px py leg axy
    have mx := seq_maps.mp px
    have my := seq_maps.mp py
    obtain ⟨p,mp,wp⟩ := hd.weave Lk.zf Lk.hw mx my
    refine (win p mp ?_).1 ((pay x y p mx my mp wp hd).2 axy)
    intro i iw turn h mh hp v sv
    rcases hd.parity Lk.zf Lk.hw iw with ⟨n,dn⟩|⟨n,j,dn,sj⟩
    · exact False.elim (turn.1 (hd.even Lk.zf Lk.hw dn))
    · have nw := hd.1.1.domain dn
      obtain ⟨k,a,b,q,u,lag,sa,ay,sb,bx,o,tu,yu⟩ := leg n nw
      have sk := (lag.resolve_left (fun a => Lk.donor.wne a.1)).2
      have wh := wp.segment px py sb sa bx ay
        (fun _ _ dm => hd.next_even Lk.zf Lk.hw dm dn sj sk)
        (fun _ _ _ dm sl => hd.next_odd Lk.zf Lk.hw dm dn sj sl) mh hp
      have tv := read a b q h v o ⟨n,k,a,b,nw,lag,sa,sb,o⟩
        ((hh h).2 ⟨i,iw,mh⟩) (.inr ⟨Lk.donor.wne,wh⟩) sv
      obtain rfl := mt.unique tu tv (mt.typed tu).1
      exact (wp i _).2 (.inr ⟨n,j,dn,sj,yu⟩)

end Bridge

end IU844
