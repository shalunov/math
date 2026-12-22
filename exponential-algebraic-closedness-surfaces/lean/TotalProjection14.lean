module
public import QFBoundary14
@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Program
open Path.RealSigns
variable {S : Type}
def totalRing (S : Type) : Params (S×ℝ) where
  test f:=∃g:(Option (S→ℝ)→ℝ)→ℝ,Writes g ∧ ∀x t,f (x,t)=g (input x t)
  const a:=⟨fun v=>v (some (fun _=>a)),writes_var _,fun _ _=>rfl⟩
  add:=by
    rintro f g ⟨a,wa,ha⟩ ⟨b,wb,hb⟩
    exact ⟨fun u=>a u+b u,writes_ring (f:=a) (g:=b) wa wb .add,fun x t=>congrArg₂ (·+·) (ha x t) (hb x t)⟩
  mul:=by
    rintro f g ⟨a,wa,ha⟩ ⟨b,wb,hb⟩
    exact ⟨fun u=>a u*b u,writes_ring (f:=a) (g:=b) wa wb .mul,fun x t=>congrArg₂ (·*·) (ha x t) (hb x t)⟩

theorem positive_boundary {f:S×ℝ→ℝ} (h:(totalRing S).test f) :
    BoundaryFinite (fun z=>0<f z) := by
  obtain ⟨g,wg,hg⟩:=h
  obtain ⟨K,H⟩:=written_germ wg id
  refine ⟨K,fun x=>?_⟩
  obtain ⟨E,hE,h⟩ := H x
  refine ⟨E,hE,fun t ht=>?_⟩
  have germ : Germ (fun s=>f (x,s)) t := by simpa only [hg,comp_id] using h t ht
  by_cases pos:0<f (x,t)
  · exact ((continuousAt_const.eventually_lt germ.1.continuousAt pos)).mono (fun y hy=>iff_of_true hy pos)
  by_cases n:f (x,t)=0
  · filter_upwards [germ.2] with s hs
    have no:f (x,s)=0:=hs.mpr n
    simp [no,n]
  have lt:=lt_of_le_of_ne (le_of_not_gt pos) n
  exact (germ.1.continuousAt.eventually_lt continuousAt_const lt).mono (fun y hy=>iff_of_false hy.not_gt pos)

theorem total_sign_boundary {P:S×ℝ→Prop} (h:Semi (totalRing S) P) : BoundaryFinite P := by
  induction h with
  | pos hf=>exact positive_boundary hf
  | neg _ ih=>
    obtain ⟨K,H⟩ := ih;refine ⟨K,fun x=>?_⟩
    obtain ⟨s,hs,h⟩ := H x
    exact ⟨s,hs,fun t ht=>(h t ht).mono fun y e=>not_congr e⟩
  | conj _ _ ih jh=>
    obtain ⟨K,H⟩:=ih;obtain ⟨L,J⟩:=jh
    refine ⟨K+L,fun x=>?_⟩
    obtain ⟨s,hs,h⟩:=H x;obtain ⟨v,hv,g⟩:=J x
    refine ⟨s∪v,(Finset.card_union_le ..).trans (Nat.add_le_add hs hv),fun t ht=>?_⟩
    simp only [Finset.mem_union,not_or] at ht
    filter_upwards [h t ht.1,g t ht.2] with y a b;exact and_congr a b

/-- All totalized scalar expressions followed by *arbitrarily alternated
unbounded* real/complex algebraic quantifiers, including complements and
full boundaries, with no global continuity assumption on the input terms. -/
theorem total_projection {P:S×ℝ→Prop} {U:Set (S×ℝ→ℂ)} (hu:Path.RealSigns.Inputs U (totalRing S) id)
    (h:Form false U P) : BoundaryFinite P :=
  total_sign_boundary (eliminate (projection tarski_query) h _ id hu)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Program
end
