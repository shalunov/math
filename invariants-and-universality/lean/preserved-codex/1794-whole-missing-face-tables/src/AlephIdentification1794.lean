import BethConstruction1794

/-! Identify the constructed power ordinals under the ground GCH hypothesis. No successor or finite-aleph sequence is supplied as an extension assumption. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {Θ : Obj.{u}}

theorem Ground.gch_step (d : Ground V) (h : GroundGCH V)
    (ha : a ∈ V) (oa : OrdinalDomain a) (o : omegaCode ⊆ a) (i : SetInitial V a)
    (hb : b ∈ V) (ob : OrdinalDomain b) (p : IsPowerOrdinal V a b) : NextInitial V a b := by
  refine ⟨d.strict_power ha oa hb ob p,p.1,fun x hx m n => ?_⟩
  obtain ⟨y,⟨hy,v,init⟩,l⟩ := PSet.mem_wf.has_min
    {y : Obj.{u} | y ∈ b ∧ a ∈ y ∧ SetInitial V y} ⟨x,hx,m,n⟩
  have next : NextInitial V a y := ⟨v,init,fun z hz t r => l z ⟨ob.trans hy hz,t,r⟩ hz⟩
  have hv := d.trans hb hy
  obtain ⟨_,_,hs,s,_,hf,fn,sur,_⟩ := h _ ha _ hv oa (ob.element hy) o i next
  obtain ⟨_,ht,t,bj⟩ := p.2
  have sub := PSet.subset_iff.mpr fun x hx =>
    (s x (d.trans ht hx)).mpr ((t x (d.trans ht hx)).mp hx)
  exact p.1 _ hy (d.compose hb ht hv (d.bij_reverse hb ht bj)
    (d.compose ht hs hv (d.inclusion ht hs sub) ⟨_,hf,fun _ h => (fn.2 _ h).2,sur⟩))

theorem BethOmega.aleph (b : BethOmega V M Θ) (d : Ground V) (h : GroundGCH V)
    (m : NextInitial V omegaCode M) : AlephOmega V M Θ := by
  refine ⟨m,b.initial d,?_⟩
  obtain ⟨u,t,rfl,r⟩ := b
  have v (n) := d.trans t.ground (t.inside n)
  have o (n) := t.ordinal.element (t.inside n)
  have lt (n) := d.strict_power (v n) (o n) (v _) (o _) (r n)
  have data (n) : omegaCode ∈ u n ∧ SetInitial V (u n) := by
    induction n with
    | zero => exact ⟨m.1,m.2.1⟩
    | succ n ih => exact ⟨(o _).trans (lt n) ih.1,(r n).1⟩
  exact ⟨u,t,rfl,fun n => d.gch_step h (v n) (o n)
    (PSet.subset_iff.mpr fun _ l => (o n).trans (data n).1 l) (data n).2 (v _) (o _) (r n)⟩

end IU1794.Extension.Internal.Ordinary.Total
end
