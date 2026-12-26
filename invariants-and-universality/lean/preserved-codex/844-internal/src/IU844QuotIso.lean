import IU844CompactIso
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000


structure QuotIso (w C c Y q f g p : M) : Prop extends CantorIso w C c f g where
  quotient : CountableQuotient w c Y q
  newmap : Maps p C Y
  comp : ∀ x y z, App f x y → App q y z → App p x z

namespace QuotIso
variable (Q : QuotIso w C c Y q f g p)
include Q

theorem reverse (xy : App f x y) (xt : App p x t) : App q y t := by
  obtain ⟨v,h⟩ := Q.quotient.1.1.1.total (Q.dec.2 _ _ (Q.dec.1.domain xy) xy)
  exact Q.newmap.1.unique (Q.comp _ _ _ xy h) xt ▸ h

theorem onto (Lk : Bridge z w) : IU842.ontoCount w Y p := by
  intro y yy
  obtain ⟨x,xc,xy⟩ := Q.quotient.1.2 y yy
  obtain ⟨a,xa⟩ := Q.enc.1.total xc
  refine ⟨⟨a,Q.comp _ _ _ ((Q.inv _ _).2 xa) xy⟩,?_⟩
  obtain ⟨e,me,enum⟩ := Q.quotient.2 y yy
  obtain ⟨B,hB⟩ := Lk.zf.sep (fun x => App p x y) C (by inside)
  let R := fun u i => ∃ v, App e i v ∧ App g v u
  have dr : Internal₂ R := by
    intro α u i hu hi
    unfold R
    inside
  have tot : ∀ u, u ∈ᵐ B → ∃ i, i ∈ᵐ w ∧ R u i := by
    intro u ub
    obtain ⟨uc,uy⟩ := (hB u).1 ub
    obtain ⟨v,uv⟩ := Q.dec.1.total uc
    obtain ⟨i,iw,iv⟩ := (enum v (Q.dec.2 _ _ uc uv)).1 (Q.reverse uv uy)
    exact ⟨i,iw,v,iv,(Q.inv _ _).1 uv⟩
  obtain ⟨h,mh,rep⟩ := Lk.zf.leastGraph Lk.hw dr B tot
  refine ⟨h,mh.fn (fun u => (hB u).trans ⟨And.right,fun uy => ⟨Q.newmap.1.domain uy,uy⟩⟩)
    (fun _ => Iff.rfl),?_⟩
  intro i j v vi vj
  obtain ⟨a,va,ai⟩ := rep i v vi
  obtain ⟨b,vb,bj⟩ := rep j v vj
  obtain rfl := me.1.unique va vb
  exact Q.enc.1.unique ai bj

theorem image (pre : Preimage g K X) (kc : Sub K C) (im : Image p K A) : Image q X A := by
  intro t
  rw [im t]
  constructor
  · rintro ⟨u,uk,ut⟩
    obtain ⟨y,uy⟩ := Q.dec.1.total (kc u uk)
    exact ⟨y,(pre y).2 ⟨u,uk,(Q.inv _ _).1 uy⟩,Q.reverse uy ut⟩
  · rintro ⟨y,yx,yt⟩
    obtain ⟨u,uk,yu⟩ := (pre y).1 yx
    exact ⟨u,uk,Q.comp _ _ _ ((Q.inv _ _).2 yu) yt⟩

theorem represented (Lk : Bridge z w) (bor : Borel w c D)
    (rep : IU842.rep z w C Y p m) : Represented w c Y q m := by
  obtain ⟨law,ρ,lr,part⟩ := rep
  obtain ⟨E,dom,gen⟩ := Lk.sigma C
  have r := (Lk.law gen.1 dom).2 lr
  obtain ⟨ν,lv,push⟩ := (Q.decMap Lk.zf bor gen).push Lk.zf bor.1 r
  refine ⟨Lk.fullLaw law,ν,⟨D,bor,lv⟩,?_⟩
  intro B by'
  obtain ⟨v,bv⟩ := law.1.val (show IU842.allY Y B from by')
  obtain ⟨u,t,uv,tv,cut⟩ := part B v bv
  obtain ⟨U,pu,vu⟩ := Q.transferValue Lk.zf bor gen r push uv
  obtain ⟨T,pt,vt⟩ := Q.transferValue Lk.zf bor gen r push tv
  obtain ⟨A,pa⟩ := Lk.zf.preimage Q.quotient.1.1.1 B
  refine ⟨A,v,pa,bv,U,T,?_,?_,vu,vt⟩
  · intro x xu
    obtain ⟨i,iu,xi⟩ := (pu x).1 xu
    obtain ⟨y,xy⟩ := Q.quotient.1.1.1.total (Q.enc.1.domain xi)
    exact (pa x).2 ⟨y,(cut i y (Q.comp _ _ _ ((Q.inv _ _).2 xi) xy)).1 iu,xy⟩
  · intro x xa
    obtain ⟨y,yb,xy⟩ := (pa x).1 xa
    obtain ⟨i,xi⟩ := Q.enc.1.total (Q.quotient.1.1.1.domain xy)
    exact (pt x).2 ⟨i,(cut i y (Q.comp _ _ _ ((Q.inv _ _).2 xi) xy)).2 yb,xi⟩

theorem singular (Lk : Bridge z w) (bor : Borel w c D) (no : ¬ HasPart w c Y q τ)
    (m : M) (rep : IU842.rep z w C Y p m) (le : IU842.leM m τ) : IU842.G m Y z := by
  obtain ⟨v,yv⟩ := rep.1.1.val (show IU842.allY Y Y from Sub.refl _)
  by_cases e : v = z
  · exact e ▸ yv
  · exact False.elim (no ⟨m,Q.represented Lk bor rep,⟨v,yv,Lk.nonempty.mpr e⟩,
      fun a x y _ => le a x y⟩)
end QuotIso


end IU844
