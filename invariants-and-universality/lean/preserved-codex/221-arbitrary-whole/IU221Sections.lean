import IU221CatLocal
import IU221Blend
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


theorem patch_dense {U : Real M} (d : Dense U) (i w : N M) (x : Real M) (k : N M) :
    ∃ z, Agree x z k ∧ OpenAt U i (patch w z) := by
  let l := plus k (lo w)
  obtain ⟨r,c,b⟩ := d i (Cyl (patch w x) l)
  have g := agreeCyl c
  refine ⟨patch (Cyl x (lo w)) r,fun j hj => ?_,?_⟩
  · rw [patch_bit]
    split
    next h => exact own _ _ _ h
    next h =>
      have u := g j (tll hj (leP _ _))
      rw [Cyl,lo_tab] at h
      rwa [patch_bit,ite_eq_right h] at u
  · have e : patch w (patch (Cyl x (lo w)) r) = r := by
      apply Real.by_bit
      intro j
      rw [patch_bit,patch_bit,Cyl,lo_tab]
      split
      next h => exact ((patch_cyl w x j h).symm.trans (g j (tll h (leQ _ _))))
      · rfl
    rwa [e]

theorem rectangle {U : Real M} (d : Dense U) (i w n u v : N M) :
    ∃ y x, InCyl y v ∧ InCyl x u ∧ OpenAt U i (patch w (blend n x y)) := by
  let x := unword u
  let y := unword v
  obtain ⟨z,hz,h⟩ := patch_dense d i w (blend n x y) (plus (lo u) (lo v))
  refine ⟨blend n y z,blend n z x,?_,?_,?_⟩
  · intro j hj
    rw [blend_bit,← hz j (tll hj (leQ _ _)),blend_bit]
    split <;> exact unword_cyl _ _ hj
  · intro j hj
    rw [blend_bit,← hz j (tll hj (leP _ _)),blend_bit]
    split <;> exact unword_cyl _ _ hj
  · have eq : blend n (blend n z x) (blend n y z) = z := by
      apply Real.by_bit
      intro j
      rw [blend_bit,blend_bit,blend_bit]
      split <;> rfl
    rwa [eq]

theorem section_filler {U : Real M} (d : Dense U) (w n : N M) :
    ∃ y : Real M, ∀ i u, ∃ x, InCyl x u ∧ OpenAt U i (patch w (blend n x y)) := by
  let P (j : N M) (y : Real M) :=
    ∃ x, InCyl x (hi j) ∧ OpenAt U (lo j) (patch w (blend n x y))
  have defin : ChoiceDef M P := by
    intro Γ A i x h r
    apply D.exR
    let a := RV.view (V.last A)
    exact (inCylD a h.up.hi).and (openD (RV.const _) h.up.lo
      (patchD (Num.const _) (blendD (Num.const _) a r.up)))
  have op (j) : Overt (P j) := by
    rintro y ⟨x,hx,q⟩
    obtain ⟨m,hm⟩ := openO _ _ _ q
    exact ⟨m,fun z hz => ⟨x,hx,hm _ (patch_move w
      (blend_move n (fun _ _ => rfl) hz))⟩⟩
  obtain ⟨V,e⟩ := open_code defin op
  have dv : Dense V := by
    intro j v
    obtain ⟨y,x,p,q,h⟩ := rectangle d (lo j) w n (hi j) v
    exact ⟨y,p,(e j y).mpr ⟨x,q,h⟩⟩
  obtain ⟨y,hy⟩ := dense_point dv
  refine ⟨y,fun i u => ?_⟩
  have h := (e _ _).mp (hy (cp i u))
  simpa only [P,hi_cp,lo_cp] using h

def ResidualOn (P : Real M → Prop) :=
  ∃ V : Real M, Dense V ∧ ∀ r, AllOpen V r → P r

theorem two_open {P Q : N M → Real M → Prop} (pd : ChoiceDef M P)
    (qd : ChoiceDef M Q) (po : ∀ i, Overt (P i)) (qo : ∀ i, Overt (Q i))
    (p : ∀ i u, ∃ x, InCyl x u ∧ P i x) (q : ∀ i u, ∃ x, InCyl x u ∧ Q i x) :
    ResidualOn (fun r => ∀ i, P i r ∧ Q i r) := by
  obtain ⟨V,e⟩ := open_code (F:=fun i r => P i r ∧ Q i r)
    (fun i r => (pd i r).and (qd i r)) (fun i => (po i).both (qo i))
  refine ⟨V,fun i u => ?_,fun r hr i => (e _ _).mp (hr i)⟩
  obtain ⟨x,a,b⟩ := p i u
  obtain ⟨m,t⟩ := po i x b
  obtain ⟨y,c,f⟩ := q i (Cyl x (plus m (lo u)))
  have g := agreeCyl c
  exact ⟨y,a.transfer (g.mono (leQ _ _)),(e i y).mpr ⟨t _ (g.mono (leP _ _)),f⟩⟩

theorem category_link (ad : AD M) (p : Partition M Y) (f : Into M I Y F) (e a : M.obj) :
    ∃ n y, ResidualOn (Link I e a F n y) := by
  obtain ⟨U,n,u,v,d,l,h⟩ := category_local ad p f e a
  obtain ⟨y,t⟩ := section_filler d v n
  let P (i : N M) (x : Real M) := OpenAt U i (patch u x)
  let Q (i : N M) (x : Real M) := OpenAt U i (patch v (blend n x y))
  have po (i) : Overt (P i) := by
    intro x hx
    obtain ⟨m,t⟩ := openO _ _ _ hx
    exact ⟨m,fun z e => t _ (patch_move u e)⟩
  have qo (i) : Overt (Q i) := by
    intro x hx
    obtain ⟨m,t⟩ := openO _ _ _ hx
    exact ⟨m,fun z e => t _ (patch_move v (blend_move n e (fun _ _ => rfl)))⟩
  have dp (i w) : ∃ x, InCyl x w ∧ P i x := by
    obtain ⟨x,hx,q⟩ := patch_dense d i u (unword w) (lo w)
    exact ⟨_,(unword_cyl w).transfer hx,q⟩
  obtain ⟨V,dv,b⟩ := two_open (P:=P) (Q:=Q)
    (fun i x => openD (RV.const _) i (patchD (Num.const _) x))
    (fun i x => openD (RV.const _) i (patchD (Num.const _) (blendD (Num.const _) x (RV.const _))))
    po qo dp t
  refine ⟨n,y,V,dv,fun r hr => ?_⟩
  have eq := h (patch u r) (patch v (blend n r y))
    (fun i => (b r hr i).1) (fun i => (b r hr i).2) (patch_cyl _ _) (patch_cyl _ _)
  rw [unchanged I e a F (tail_patch _ _),unchanged I e a F (tail_patch _ _)] at eq
  apply eq
  intro j hj q
  rw [patch_bit,patch_bit,ite_eq_right (nlt hj),← l,ite_eq_right (nlt hj),blend_bit,ite_eq_left q]

end IU221FO
