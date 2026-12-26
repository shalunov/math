import IU892WordOmissions
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c d mu r a b e v k x y z s : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
variable (ad : AD w)

def Supported (r mu k c w : X) := Sub r k ∧
  ∀ x s a, x ∈ₘ r → Word s w → Sub s x → Cylinder a s k → ¬ NullBorel mu a c w

def RightDense (d r w : X) := Sub d r ∧ ∀ x s, x ∈ₘ d → Word s w → Sub s x →
  ∃ y, y ∈ₘ r ∧ Sub s y ∧ Before w x y

include Z hw hc hm ad in
theorem support_part (cl : Closed k c w) :
    ∃ r e, GD r c w ∧ DiffSet r k e ∧ NullBorel mu e c w ∧ Supported r mu k c w := by
  let P (k mu c w s t : X) := ∀ a, Cylinder a s k → NullBorel mu a c w → Sub a t
  have dp : ∀ {α : Type u} (k mu c w s t : α), D fun v : α → X => P (v k) (v mu) (v c) (v w) (v s) (v t) := by
    intro α k mu c w s t
    unfold P
    apply D.all; apply D.imp; apply D.Cylinder; apply D.imp; apply D.NullBorel; apply D.sub
  obtain ⟨r,e,gr,dr,ne,cover⟩ := omit_words Z hw hc hm ad (closed_GD Z hw hc cl) (P:=P) dp (by
    intro s hs
    obtain ⟨a,h⟩ := Z.cylinder k s
    by_cases hn : NullBorel mu a c w
    · exact ⟨a,closed_cylinder Z hw hc cl hs h,hn,fun b t _ x p => (h x).mpr ((t x).mp p)⟩
    obtain ⟨z,hz⟩ := Z.empty
    obtain ⟨cz,nz⟩ := empty_closed_null Z hw hc hm hz
    refine ⟨z,cz,nz,fun b t n => ?_⟩
    have eq := Z.ext fun x => (t x).trans (h x).symm
    exact (hn (eq ▸ n)).elim)
  refine ⟨r,e,gr,dr,ne,fun _ h => ((dr _).mp h).1,fun x s a xr hs sx u n => ?_⟩
  obtain ⟨t,te,tp⟩ := cover s hs
  obtain ⟨xk,xe⟩ := (dr x).mp xr
  exact xe (te x (tp a u n x ((u x).mpr ⟨xk,sx⟩)))

def Last (w r s t : X) := ∀ x, x ∈ₘ t ↔ x ∈ₘ r ∧ Sub s x ∧
  ∀ y, y ∈ₘ r → Sub s y → ¬ Before w x y

theorem lastD {α : Type*} (w r s t : α) :
    D fun v : α → X => Last (v w) (v r) (v s) (v t) := by
  unfold Last
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom
  apply D.conj; apply D.sub; apply D.all; apply D.imp; apply D.atom
  apply D.imp; apply D.sub; apply D.neg; apply beforeD

include Z hw hc hm in
theorem last_null (cl : Closed k c w) (atoms : NoPointMass mu k c w)
    (rk : Sub r k) (s : X) :
    ∃ t, Closed t c w ∧ NullBorel mu t c w ∧ Last w r s t := by
  obtain ⟨t,ht⟩ := Z.cut r (fun v => Sub (v (param s)) (v arg) ∧
    ∀ y, y ∈ₘ v (param r) → Sub (v (param s)) y → ¬ Before (v (param w)) (v arg) y)
    (by apply D.conj; apply D.sub; apply D.all; apply D.imp; apply D.atom
        apply D.imp; apply D.sub; apply D.neg; apply beforeD)
  change Last w r s t at ht
  by_cases ex : ∃ x, x ∈ₘ t
  · obtain ⟨x,hx⟩ := ex
    obtain ⟨xr,sx,m⟩ := (ht x).mp hx
    have xk := rk x xr
    have sing : Singleton t x := by
      intro y
      refine ⟨fun hy => ?_,fun e => e.symm ▸ hx⟩
      obtain ⟨yr,sy,n⟩ := (ht y).mp hy
      exact ((before_cases Z hw hc (cl.1 _ (rk _ yr)) (cl.1 _ xk)).resolve_left
        (n x xr sx)).resolve_right (m y yr sy)
    exact ⟨t,singleton_closed Z hw hc (cl.1 x xk) sing,atoms x t xk sing,ht⟩
  obtain ⟨ct,nt⟩ := empty_closed_null Z hw hc hm (z:=t) (fun x u => ex ⟨x,u⟩)
  exact ⟨t,ct,nt,ht⟩

include Z hw hc hm ad in
theorem conull_order (cl : Closed k c w) (atoms : NoPointMass mu k c w) :
    ∃ d r e, GD d c w ∧ DiffSet d k e ∧ NullBorel mu e c w ∧
      Supported r mu k c w ∧ RightDense d r w := by
  obtain ⟨r,e,gr,dr,ne,sup⟩ := support_part Z hw hc hm ad cl
  obtain ⟨d,l,gd,dd,nl,j⟩ := omit_words Z hw hc hm ad gr (P:=fun r _ _ w => Last w r)
    (fun r _ _ w s a => lastD w r s a) (fun s _ => last_null Z hw hc hm cl atoms sup.1 s)
  obtain ⟨u,hu⟩ := Z.join e l
  refine ⟨d,r,u,gd,?_,null_join Z hw hm ne nl hu,sup,fun x h => ((dd _).mp h).1,?_⟩
  · intro x
    rw [dd x,dr x,hu x]
    exact ⟨fun h => ⟨h.1.1,fun v => v.elim h.1.2 h.2⟩,
      fun h => ⟨⟨h.1,fun v => h.2 (.inl v)⟩,fun v => h.2 (.inr v)⟩⟩
  intro x s xd hs sx
  obtain ⟨t,sub,z⟩ := j s hs
  obtain ⟨xr,xl⟩ := (dd x).mp xd
  by_contra bad
  exact xl (sub _ ((z x).mpr ⟨xr,sx,fun y yr sy l => bad ⟨y,yr,sy,l⟩⟩))

#print axioms conull_order
end IU892Transfer
