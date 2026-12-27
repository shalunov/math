import RootContraction1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R T U p f P x y : M.obj}

theorem Exponent.reflects_order (e : Exponent M Q R T U p f P)
    (hx : M.mem x R) (hy : M.mem y R) (l : M.sub (M.app P y) (M.app P x)) : M.sub y x := by
  have t : Tables M Q T U := ⟨e.fractions,e.rows⟩
  have cx := (e.line _).mp hx
  have cy := (e.line _).mp hy
  intro r hr
  obtain ⟨b,rfl⟩ := (e.fractions _).mp (cy.sub _ hr)
  apply Classical.byContradiction
  intro no
  have pos : M.app P x ≠ Q := fun k => no ((e.nonzero hx k).symm ▸ e.fractions.has b)
  obtain ⟨a,h,ha⟩ := cy.round _ hr
  obtain ⟨s,c,hs,m,n⟩ := factor_between h
  obtain ⟨w,d,v,hd,nd,p',hv⟩ := scaled_window e.fractions
    ((e.line _).mp (e.map.2 _ hx).1) pos hs
  obtain ⟨u,k,α,β,γ,i,j,g,y1,y2⟩ := (e.upper _ hx _).mp
    (show M.mem (frac v) (M.app P x) from hv)
  have le := le_radius n.1 ((radius_le_total b α).resolve_right (fun o => no (cx.upper _ _ o i)))
  have shrink {r : Radius M} (q : (unitRadius M).le r) (z : RootTest M U α r u) :
      RootTest M U a r w :=
    t.contract hs.1 q m p' (t.root_base le (t.root_output k.1 z))
  obtain ⟨δ,hδ,h'⟩ := e.gt
  have v' := (e.line _).mp e.cut
  have db := (radius_le_total δ β).resolve_right (fun o => h' (v'.upper _ _ o j))
  have upper := shrink (e.unit_bound j) y1
  apply nd
  apply l
  apply (e.upper _ hy _).mpr
  rcases radius_le_total γ δ with u'|u'
  · exact ⟨w,hd,a,β,δ,ha,j,h',upper,shrink (le_radius (unit_le_two M) hδ.1)
      (t.shrink_bracket db u' y1 y2)⟩
  · exact ⟨w,hd,a,β,γ,ha,j,g,upper,shrink (le_radius (le_radius (unit_le_two M) hδ.1) u') y2⟩

theorem Exponent.injective (e : Exponent M Q R T U p f P) : M.InjOn P R := by
  intro x y hx hy k
  have l := e.reflects_order hx hy (fun _ v => k.symm ▸ v)
  have m := e.reflects_order hy hx (fun _ v => k ▸ v)
  exact M.laws.ext _ _ (fun i => ⟨m i,l i⟩)

def RootGraph (M : ZFCModel.{0}) (R P B : M.obj) :=
  M.Map B R R ∧ (∀ x, M.mem x R → M.app P (M.app B x) = x ∧ M.app B (M.app P x) = x) ∧
    ∀ x y, M.mem x R → M.mem y R → (M.sub (M.app B x) (M.app B y) ↔ M.sub x y)

theorem Exponent.root (e : Exponent M Q R T U p f P) : ∃ B, RootGraph M R P B := by
  obtain ⟨_,r⟩ := M.relate R R (M.env P) (fun v => M.atPair (v 2) (v 1) (v 0)) (by sets16410)
  obtain ⟨B,b,j⟩ := ZFCModel.select r (fun x hx => by
    obtain ⟨a,k,rfl⟩ := e.onto _ hx
    exact ⟨a,k,(e.map.2 _ k).2⟩)
  have v (x) (hx : M.mem x R) : M.app P (M.app B x) = x := map_at e.map (j _ hx)
  refine ⟨B,b,fun x hx => ⟨v _ hx,e.injective _ _ (b.2 _ (e.map.2 _ hx).1).1 hx
    (v _ (e.map.2 _ hx).1)⟩,?_⟩
  intro x y hx hy
  have u := (b.2 _ hx).1
  have w := (b.2 _ hy).1
  have h := Iff.intro (e.monotone w u) (e.reflects_order w u)
  rw [v _ hx,v _ hy] at h
  exact h

end IU1796.History
