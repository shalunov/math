import FirstJump.Internal.Estimates.Interleaved

/-! The rank of the interleaved pair is an actual address map into
the H grid. All purely combinatorial and scalar requirements on a
common refinement can be met at every prescribed precision. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Rounding
open FirstJump.Coding.Internal
variable {H : N M → Real M → N M → Fn M}
open RR.Internal.Cubical FirstJump.Scalar.Internal
variable {B U : N M} {ℓ : N M}

def pairIndex (cm : Coins B) (cu : Coins U) (i j : N M) :=
  rank (join (point cm i) (point cu j)) (plus cm.width cu.width)

theorem pair_address (cm : Coins B) (cu : Coins U) (e : cm.width = cu.width) :
    Address B U (pow (plus cm.width cu.width)) (pairIndex cm cu) := by
  refine ⟨fun i j => rankD ((pointD cm i).join (pointD cu j)) (Num.const _),
    fun _ _ _ _ => rank_bound _ _,?_⟩
  intro i j k l a b c d h
  unfold pairIndex at h
  rw [←e] at h
  have z := rank_inj h
  have w : Agree (join (point cm i) (point cu j)) (join (point cm k) (point cu l))
      (ev cm.width) := agreeCyl (by unfold ev;rw [z];exact IU821FO.own _ _)
  obtain ⟨s,t⟩ := agree_parts w
  exact ⟨point_injective cm a c s,point_injective cu b d (by rw [←e];exact t)⟩

theorem canonical_layout (ad : AD M) (h : triple (1 : N M) ≤ ℓ)
    (q : Selector M) (H : N M → Real M → N M → Fn M) (d m b : N M) :
    ∃ t : Layout M, t.cm.width = m ∧ t.cu.width = m ∧
      t.addr = pairIndex t.cm t.cu ∧ t.Good q ∧
      ∀ X, (t.frame X).Fits H d ∧ (Strip ℓ X → Thin (fun r => ¬(t.frame X).D r) b) := by
  obtain ⟨n,u⟩ := Layout.loss ad h b m
  let j := pos (Coding.Internal.plan H) d
  obtain ⟨cr,r⟩ := widthCoins (plus n (plus q.l (ev j)))
  obtain ⟨cm,v⟩ := widthCoins m
  obtain ⟨ct,p⟩ := widthCoins j
  let t : Layout M := ⟨_,_,_,_,cr,cm,cm,ct,pairIndex cm cm⟩
  have w : q.l ≤ cr.width := by rw [r]; exact ll (leP _ _) (leQ _ _)
  have f : ev j ≤ cr.width := by rw [r]; exact ll (leQ _ _) (leQ _ _)
  have a : n ≤ cr.width := by rw [r]; exact leP _ _
  exact ⟨t,v,v,rfl,⟨pair_address _ _ rfl,w⟩,fun X => ⟨⟨p,f⟩,u t v a X⟩⟩

end FirstJump.Internal.Estimates
