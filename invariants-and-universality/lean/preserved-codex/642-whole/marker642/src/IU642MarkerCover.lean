import IU642MarkerBand

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

/-- All binary prefixes of length k may vary freely before one common suffix. -/
def Secured (r : Real M) (j k t : N M) :=
  ∀ x : Real M, (∀ i, k ≤ i → i < lo t → bit x i = bool (look t i)) → TestAt r j x

def Further (r : Real M) (j k w t : N M) :=
  lo w < lo t ∧ Pre w t ∧ Secured r j k t

theorem dsecured (r : Real M) (a : Num A i) (b : Num A j) (c : Num A k) :
    D A (fun z => Secured r (i z) (j z) (k z)) := by
  unfold Secured TestAt
  apply allReals
  have x := RV.view (V.last A)
  have n := Num.norm (V.last A.up)
  apply D.imp
  · apply D.allN
    exact (b.up.up.le n).imp ((n.lt c.up.up.lo).imp
      ((x.bit.up.call n).eq (c.up.up.look n).bool))
  apply D.exN
  exact (((Num.const 0).cp (a.up.up.cp n)).v.mem (V.const _)).and (dfits x.up n)

theorem dfurther (r : Real M) {t : Γ → N M} (a : Num A i) (b : Num A j)
    (c : Num A k) (d : Num A t) :
    D A (fun z => Further r (i z) (j z) (k z) (t z)) :=
  (c.lo.lt d.lo).and ((D.pre c d).and (dsecured r a b d))

def changeBit (w k b : N M) := tab (lo w) (fun i => if i = k then b else look w i)
theorem change_look {w i : N M} (h : i < lo w) (k b : N M) :
    look (changeBit w k b) i = if i = k then b else look w i :=
  look_tab (a:=fun j => if j = k then b else look w j) (graph_exists (by fpure)) h
theorem change_size (w k b : N M) : lo (changeBit w k b) = lo w := lo_tab _ _

theorem secure_next {r : Real M} {j k : N M}
    (ih : ∀ w, k ≤ lo w → ∃ t, Further r j k w t)
    (w : N M) (hw : S k ≤ lo w) : ∃ t, Further r j (S k) w t := by
  have kw := Sle.mp hw
  obtain ⟨u,h₀,p₀,q₀⟩ := ih (changeBit w k 0) (by rw [change_size]; exact le_of_lt kw)
  rw [change_size] at h₀
  have ku := trans kw h₀
  obtain ⟨v,h₁,p₁,q₁⟩ := ih (changeBit u k 1) (by rw [change_size]; exact le_of_lt ku)
  rw [change_size] at h₁
  let t := put w v
  have len : lo t = lo v := by rw [show t = put w v from rfl,size_put,stop,ite_eq_left (trans h₀ h₁)]
  have uv (i) (ki : k < i) (iu : i < lo u) : look u i = look v i := by
    have h := p₁.2 i (by rw [change_size]; exact iu)
    rwa [change_look iu,ite_eq_right (Ne.symm (ne_of_lt ki))] at h
  have vt (i) (ki : k < i) (iv : i < lo v) : look t i = look v i := by
    have it := iv
    rw [← len] at it
    rw [show t = put w v from rfl,look_put it]
    split
    next iw =>
      have h := p₀.2 i (by rw [change_size]; exact iw)
      rw [change_look iw,ite_eq_right (Ne.symm (ne_of_lt ki))] at h
      exact h.trans (uv i ki (trans iw h₀))
    next => rfl
  refine ⟨t,grow _ _,prePut _ _,fun x e => ?_⟩
  have endv (i) (ki : k < i) (iv : i < lo v) : bit x i = bool (look v i) := by
    rw [e i (Sle.mpr ki) (by rwa [len]),vt i ki iv]
  by_cases z : bit x k = 0
  · apply q₀ x
    intro i h iu
    rcases h with eq|h
    · subst i
      rw [← p₀.2 k (by rw [change_size]; exact kw),change_look kw,ite_eq_left rfl,z]
      simp
    rw [uv i h iu]; exact endv i h (trans iu h₁)
  apply q₁ x
  intro i h iv
  rcases h with eq|h
  · subst i
    rw [← p₁.2 k (by rw [change_size]; exact ku),change_look ku,ite_eq_left rfl]
    unfold bit at z ⊢
    split
    · simp
    · exact (z (ite_eq_right (by assumption))).elim
  exact endv i h iv

theorem further_exists {r : Real M} (h : DenseTests r) (j k : N M) :
    ∀ w, k ≤ lo w → ∃ t, Further r j k w t := by
  apply D.ind (r:=fun i => ∀ w, i ≤ lo w → ∃ t, Further r j i w t) _ _ _ k
  · apply D.allN
    apply D.imp; · fd
    apply D.exN
    apply dfurther <;> fd
  · intro w _
    obtain ⟨t,u,v,a⟩ := enters r h j w
    refine ⟨t,u,v,fun x f => ?_⟩
    have e : Fits x t := fun i hi => f i (zle _) hi
    obtain ⟨l,_,p,q⟩ := a.extend ((paddedFits t).compare e)
    exact ⟨l,p,q⟩
  · exact fun _ => secure_next

def filler (r : Real M) (j k : N M) := least (Further r j k (initial (blank M) k))
theorem filler_num (r : Real M) (a : Num A i) (b : Num A j) :
    Num A (fun z => filler r (i z) (j z)) := by
  apply Num.pick (r:=fun z => First (Further r (i z) (j z) (initial (blank M) (j z))))
  have m := Num.norm (V.last A)
  have n := Num.norm (V.last A.up)
  have q := dinit (RV.const (blank M)) b
  exact (dfurther r a.up b.up q.up m).and
    (D.allN (r:=fun (z : Γ × M.obj) k => k < asN M z.2 →
      ¬ Further r (i z.1) (j z.1) (initial (blank M) (j z.1)) k)
      ((n.lt m.up).imp (dfurther r a.up.up b.up.up q.up.up n).neg))

theorem filler_spec {r : Real M} (h : DenseTests r) (j k : N M) :
    k < lo (filler r j k) ∧ Secured r j k (filler r j k) := by
  have u := (least_spec (P:=Further r j k (initial (blank M) k))
    (dfurther r (Num.const _) (Num.const _) (Num.const _) (Num.norm (V.root _)))
    (further_exists h j k _ (by rw [initial,lo_tab]))).1
  exact ⟨by simpa only [filler,initial,lo_tab] using u.1,u.2.2⟩
end IU823FO.CM642
