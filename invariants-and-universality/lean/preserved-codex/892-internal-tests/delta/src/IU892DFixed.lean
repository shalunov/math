import IU892DPlan

/-! One common palette for all levels of a fixed budget. The
chosen depth is the least one working for the remaining set. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


variable {H L T : M}
theorem fix_depth (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : BorelSet a c w)
    (ht : ∀ x s, x ∈ₘ a → Singleton s x → NullBorel mu s c w) (hd : d ∈ₘ w) :
    ∃ b n H j, FixedPalette a mu d w b n H j := by
  obtain ⟨j,hj⟩ := Z.succ d
  obtain ⟨k,hk,hthin⟩ := thin_bins Z hw hc hm ha ht (hw.1.2 d j hd hj)
  obtain ⟨s,hs⟩ := Z.cut w (fun e => SmallDepth (e arg) (e (param a))
    (e (param mu)) (e (param j)) (e (param w))) (by apply D.SmallDepth)
  change ∀ i, i ∈ₘ s ↔ i ∈ₘ w ∧ SmallDepth i a mu j w at hs
  obtain ⟨n,hn,least⟩ := Z.foundation s ⟨k,(hs k).mpr ⟨hk,hthin⟩⟩
  obtain ⟨hnw,hsmall⟩ := (hs _).mp hn
  obtain ⟨b,hb,_⟩ := hc
  obtain ⟨H,hH⟩ := Z.maps n b
  exact ⟨b,n,H,j,hj,hb,hnw,hsmall,fun i hi h => least i hi
    ((hs i).mpr ⟨hw.closed Z hnw _ hi,h⟩),hH⟩

theorem palette_eq {b' n' H' j' : M} (Z : ZF M) (hw : Omega w)
    (h : FixedPalette a mu d w b n H j) (h' : FixedPalette a mu d w b' n' H' j') :
    b = b' ∧ n = n' ∧ H = H' ∧ j = j' := by
  obtain ⟨hj,hb,hn,hs,hm,hH⟩ := h
  obtain ⟨hj',hb',hn',hs',hm',hH'⟩ := h'
  have ej := BM.succ_eq Z hj' hj
  have eb := BaireCat.same_binary Z hb' hb
  subst j' b'
  have en : n = n' := by
    rcases hw.trichotomy Z hn hn' with h|h|h
    · exact (hm' n h hs).elim
    · exact h
    · exact (hm n' h hs').elim
  subst n'
  exact ⟨rfl,rfl,Z.ext fun x => (hH x).trans (hH' x).symm,rfl⟩

theorem planned_exists (Z : ZF M) (hw : Omega w) (hc : CantorSpace c w)
    (hm : Probability mu c w) (ha : BorelSet a c w)
    (ht : ∀ x s, x ∈ₘ a → Singleton s x → NullBorel mu s c w) (hd : d ∈ₘ w)
    (hk : k ∈ₘ w) : ∃ L, Planned L a c mu d w k := by
  obtain ⟨b,n,H,j,h⟩ := fix_depth Z hw hc hm ha ht hd
  obtain ⟨hj,hb,hn,hs,_,hH⟩ := id h
  obtain ⟨T,hT⟩ := Z.maps k b
  obtain ⟨L,hL⟩ := color_list Z hw hc hb hk hn hT hH ha hd hj (mu := mu) (by
    intro s v hns hv
    have hsn := (hH s).mp hns
    exact hs s v ⟨b,n,hb,hn,hsn⟩ hsn.1 hv)
  exact ⟨L,b,n,H,j,T,h,hT,hL⟩

theorem plan_at_palette (Z : ZF M) (hw : Omega w) (h : FixedPalette a mu d w b n H j)
    (hT : PowerOf T k b) (hl : Planned L a c mu d w k) : ColorList L T H a c mu d j w := by
  obtain ⟨b',n',H',j',T',h',hT',hL⟩ := hl
  obtain ⟨rfl,rfl,rfl,rfl⟩ := palette_eq Z hw h h'
  have eq : T' = T := Z.ext fun x => (hT' x).trans (hT x).symm
  exact eq ▸ hL

#check planned_exists
#check plan_at_palette
#print axioms planned_exists
#print axioms plan_at_palette
end DMeasure
end IU.SmallTests
