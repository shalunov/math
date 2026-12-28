import IU1712ScaleRule
import IU1772UniformDigits
/-! Boundedness at each proper initial segment, and spacing by successor
cardinals. All the bounds here are ordinals of the one transitive ground. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion Thin Uniform
variable {M D L F i V n x f y b a O : ZFSet.{u}}

/-- The prescribed singular initial ordinal, including its precise index
and internal cardinal inequality. No external comparison of sizes occurs. -/
structure Target (M a L : ZFSet.{u}) : Prop where
  index : a ∈ M
  bound : L ∈ M
  singular : Singular M L
  enumeration : AlephAt M a L
  gap : ∃ O ∈ M, Digits O ∧ SumBelow M a O L

def GCH (M : ZFSet.{u}) := ∀ r ∈ M, Relative.Infinite M r → GCHAt M r

theorem Target.setup (W : Space M) (h : Target M a L) (g : GCH M) :
    a ∈ L ∧ ∃ D ∈ L, Hyp M D L := by
  obtain ⟨O,om,o,k⟩ := h.gap
  obtain ⟨D,dl,c⟩ := h.singular.2
  exact ⟨small_index W h.bound h.index om (W.down om (o.mem 0)) h.enumeration k,
    _,dl,⟨g,W.down h.bound dl,h.bound,h.singular,c⟩⟩

theorem next_infinite (p : Relative.Infinite M a) (n : Next M a b) :
    Relative.Infinite M b :=
  ⟨n.2.1, fun f => p.2 ⟨p.1.1,f.2.2 _ n.1,fun _ h => f.2.2 _ (n.2.1.1.1 _ n.1 _ h)⟩⟩

theorem scale_from_room (W : Space M) (h : Hyp M D L)
    (above : ∀ x ∈ L, ∃ a ∈ L, Relative.Infinite M a ∧ x ∈ a)
    (succ : ∀ a ∈ L, Relative.Infinite M a → ∃ b ∈ L, Next M a b ∧ Regular M b) :
    ∃ V ∈ M, Scale M D L V := by
  have o := h.singular.1.1.1
  have unb : High L L := by
    intro x xl
    obtain ⟨a,al,_,xa⟩ := above _ xl
    exact ⟨_,al,xa⟩
  apply scale_of_step W h
  intro F _ co i hi f fm seq
  obtain ⟨x,xl,xbd⟩ := prior h hi fm seq.1
  obtain ⟨y,fy,u⟩ := co.1.2 i hi
  have yl := (pair_mem_prod.mp (co.1.1 fy)).2
  obtain ⟨z,zl,xz,yz⟩ := join_cut o unb xl yl
  obtain ⟨w,wl,zw,dw⟩ := join_cut o unb zl (delta_lt h)
  obtain ⟨a,al,ia,wa⟩ := above w wl
  obtain ⟨r,rl,ar,_⟩ := succ a al ia
  obtain ⟨b,bl,rb,_⟩ := succ r rl (next_infinite ia ar)
  obtain ⟨c,cl,bc,_⟩ := succ b bl (next_infinite (next_infinite ia ar) rb)
  have ic := next_infinite (next_infinite (next_infinite ia ar) rb) bc
  obtain ⟨n,nl,cn,rn⟩ := succ c cl ic
  have on' := o.sub nl
  have bn := on'.1 _ cn.1 _ bc.1
  have an := on'.1 _ (on'.1 _ bn _ rb.1) _ ar.1
  have wn := on'.1 _ an _ wa
  refine ⟨_,nl,on'.1 _ wn _ dw,rn,next_infinite ic cn,?_,_,bn,_,cn.1,rb.2.1,bc,?_⟩
  · intro t _ e
    exact (u _ e).symm ▸ on'.1 _ (on'.1 _ wn _ zw) _ yz
  intro j ji t tl p
  have it := (seq.2 _ ji _ p).2.2.1
  obtain ⟨s,sl,ts,_⟩ := succ t tl it
  obtain ⟨e,_,se,_⟩ := succ s sl (next_infinite it ts)
  have ta := ia.1.1.1 _ wa _ (o.2.1 _ wl _ zw _ (o.2.1 _ zl _ xz _ (xbd _ ji _ tl p)))
  have sr : s ∈ r := by
    by_cases eq : s = a
    · exact eq.symm ▸ ar.1
    exact ar.2.1.1.1 _ ar.1 _ (ord_cut ts.2.1.1 ia.1.1 (next_below ia.1 ts ta) eq)
  have eb : e ∈ b := by
    by_cases eq : e = r
    · exact eq.symm ▸ rb.1
    exact rb.2.1.1.1 _ rb.1 _ (ord_cut se.2.1.1 ar.2.1.1 (next_below ar.2.1 se sr) eq)
  exact ⟨_,rb.2.1.1.1 _ rb.1 _ sr,_,eb,ts,se⟩

end IU1712.Pairing
end
