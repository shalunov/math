import IU841LawEquiv

/-! Both outputs of §8.4.2 on the unchanged §8.4.1 Data.
The second output uses the same quotient image and strict excess over one. -/
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}


theorem comparison (h : d.Inputs K) :
    ∀ κ, d.prob d.Y κ → ∃ R, d.largest κ R := by
  intro κ hk
  have n := allNamed h.zf d.Y
  have F := (zf842 h.zf).fullField d.Y
  obtain ⟨k,ck⟩ := toCuts h n hk.1.1
  obtain ⟨r,rr,rk,best⟩ := (comparison842 h k ((ck.prob h F).mp hk)).1
  obtain ⟨R,cr⟩ := fromCuts h n rr.1.1
  refine ⟨R,(cr.rep h).mpr rr,(cr.order h ck).mpr rk,?_⟩
  intro p rp pk
  obtain ⟨m,cm⟩ := toCuts h n rp.1.1
  exact (cm.order h cr).mpr (best m ((cm.rep h).mp rp) ((cm.order h ck).mp pk))

theorem compactAvoidance (h : d.Inputs K)
    (τ : M) (pt : d.prob d.Y τ)
    (sing : ∀ p, d.represented p → below p τ → ap p d.Y d.O)
    (ρ ε : M) (pr : d.law d.bor ρ ∧ ap ρ d.C d.I)
    (pe : d.num ε) (nz : ε ≠ d.O) :
    ∃ k a r s, d.compact k ∧ ap ρ k r ∧ d.plus r ε s ∧ le d.I s ∧ d.I ≠ s ∧
      spec a (fun y => ∃ x, E x k ∧ ap d.q x y) ∧ ap τ a d.O := by
  have n := allNamed h.zf d.Y
  have F := (zf842 h.zf).fullField d.Y
  obtain ⟨t,ct⟩ := toCuts h n pt.1.1
  obtain ⟨p,cp⟩ := toCuts h (nativeBor h).1 pr.1.1
  obtain ⟨e,me,_⟩ := matchExists h pe
  have ne : e ≠ d.z := by
    intro eq
    subst e
    exact nz ((matchBack h (matchZero h).2.1).unique me (matchZero h))
  have prob := (ct.prob h F).mp pt
  have pp := (cp.prob h (nativeBor h).2).mp pr
  have sg : ∀ m, cutRep d m → IU842.leM m t → ap m d.Y d.z := by
    intro m rm mt
    obtain ⟨u,cu⟩ := fromCuts h n rm.1.1
    exact cu.forward h (sing u ((cu.rep h).mpr rm) ((cu.order h ct).mpr mt)) (matchZero h)
  obtain ⟨k,a,v,w,u,hk,kv,add,one,uw,nw,im,az⟩ :=
    (comparison842 h t prob).2 t prob sg p e pp me.2.1 ne
  obtain ⟨r,rv,_⟩ := matchBack h (pp.1.1.typed kv).2
  obtain ⟨s,sw,_⟩ := matchBack h add.1
  refine ⟨k,a,r,s,hk,cp.backward h kv rv,(matchPlus h rv me sw).mpr add,
    (matchOrder h (matchOne h one) sw).mpr uw,?_,im,ct.backward h az (matchZero h)⟩
  intro eq
  subst s
  exact nw ((matchExists h h.unitCode.1).unique (matchOne h one) sw)

end IU841.Link
