import IU222GridHaar
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {F : N M → Real M → Real M} {n w : N M} {r : Real M}

def state (f : M.obj) (i : N M) := view M (read M f i.v)
def letter (w i : N M) := lo (pop w i)
def Route (F : N M → Real M → Real M) (w n : N M) (r : Real M) (f : M.obj) :=
  (state f 0).v = r.v ∧ ∀ i, i < n →
    (state f (S i)).v = (F (letter w i) (state f i)).v
def follow (F : N M → Real M → Real M) (w n : N M) (r : Real M) :=
  view M (pick M.empty (fun z => ∃ f, Route F w n r f ∧ z = (state f n).v))

theorem stateD {f : Γ → M.obj} {i : Γ → N M} (a : V A f) (v : Num A i) :
    RV A (fun t => state (f t) (i t)) := RV.view (a.rd v.v)
theorem letterD {w i : Γ → N M} (a : Num A w) (v : Num A i) :
    Num A (fun t => letter (w t) (i t)) :=
  (Num.iter (s:=fun _ _ x => hi x) a v (Num.norm (V.last A.up)).hi).lo

theorem routeD (d : Signals M F) {w i : Γ → N M} {x : Γ → Real M} {f : Γ → M.obj}
    (a : Num A w) (v : Num A i) (y : RV A x) (l : V A f) :
    D A (fun t => Route F (w t) (i t) (x t) (f t)) := by
  let j := Num.norm (V.last A)
  exact ((stateD l (Num.const _)).v.eq y.v).and (D.allN ((j.lt v.up).imp
    ((stateD l.up j.s).v.eq (d (letterD a.up j) (stateD l.up j)).v)))

theorem followD (d : Signals M F) {w i : Γ → N M} {x : Γ → Real M}
    (a : Num A w) (v : Num A i) (y : RV A x) :
    RV A (fun t => follow F (w t) (i t) (x t)) := by
  let l := V.last A.up
  apply RV.view
  apply V.pick
  · exact V.const _
  apply D.ex
  exact (routeD d a.up.up v.up.up y.up.up l).and
    ((V.last A).up.eq (stateD l v.up.up).v)

theorem has_route (d : Signals M F) (w n : N M) (r : Real M) : ∃ f, Route F w n r f := by
  apply D.ind (r:=fun m => ∃ f, Route F w m r f) _ _ _ n
  · exact D.ex (routeD d (Num.const _) (Num.norm (V.root M)).up (RV.const _) (V.last _))
  · obtain ⟨f,a⟩ := seq_exists M (f:=fun _ => r.v) (V.const _)
    exact ⟨f,by rw [state,a,view_eq],fun i h => (lt0 _ h).elim⟩
  · rintro i ⟨f,h,t⟩
    let z := F (letter w i) (state f i)
    let j := Num.norm (V.root M)
    obtain ⟨g,a⟩ := seq_exists M (f:=fun k => if k = S i then z.v else (state f k).v)
      (V.ite (j.eq (Num.const _)) (V.const _) (stateD (V.const _) j).v)
    have u (k : N M) (l : k ≤ i) : state g k = state f k := by
      rw [state,a,ite_eq_right (ne_of_lt (ltS.mpr l)),view_eq]
    refine ⟨g,by rwa [u _ (zle _)],fun k l => ?_⟩
    rw [u _ (ltS.mp l)]
    rcases ltS.mp l with rfl|e
    · rw [state,a,ite_eq_left rfl,view_eq]
    rw [u _ (Sle.mpr e),t _ e]

theorem route_eq {f : M.obj} (h : Route F w n r f) :
    follow F w n r = state f n := by
  have z : ∀ v, (∃ g, Route F w n r g ∧ v = (state g n).v) → v = (state f n).v := by
    rintro _ ⟨g,v,rfl⟩
    suffices ∀ i, i ≤ n → (state g i).v = (state f i).v from this n (refl _)
    intro k
    apply D.ind (r:=fun i => i ≤ n → (state g i).v = (state f i).v) _ _ _ k
    · let i := Num.norm (V.root M)
      exact (i.le (Num.const _)).imp ((stateD (V.const _) i).v.eq (stateD (V.const _) i).v)
    · exact fun _ => v.1.trans h.1.symm
    intro i ih l
    rw [v.2 _ (Sle.mp l),h.2 _ (Sle.mp l),Real.ext (ih (.inr (Sle.mp l)))]
  rw [follow,pick_spec (b:=M.empty) ⟨f,h,rfl⟩ z,view_eq]

theorem follow_zero (d : Signals M F) (w : N M) (r : Real M) : follow F w 0 r = r := by
  obtain ⟨f,h⟩ := has_route d w 0 r
  exact (route_eq h).trans (Real.ext h.1)

theorem follow_s (d : Signals M F) (w n : N M) (r : Real M) :
    follow F w (S n) r = F (letter w n) (follow F w n r) := by
  obtain ⟨f,h⟩ := has_route d w (S n) r
  have a : Route F w n r f := ⟨h.1,fun i l => h.2 i (trans l (next _))⟩
  rw [route_eq h,route_eq a,Real.ext (h.2 _ (next _))]

theorem follow_tail (d : Signals M F) (w n : N M) (r : Real M) :
    follow F w (S n) r = follow F (hi w) n (F (lo w) r) := by
  apply D.ind (r:=fun i => follow F w (S i) r = follow F (hi w) i (F (lo w) r)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact ((followD d (Num.const _) i.s (RV.const _)).v.eq
      (followD d (Num.const _) i (RV.const _)).v).congr
        (fun _ => ⟨Real.ext,congrArg Real.v⟩)
  · have u : pop w 0 = w := iter_zero _ (fun _ j => j.hi)
    rw [follow_s d,follow_zero d,follow_zero d,letter,u]
  intro i ih
  rw [follow_s d _ (S i),follow_s d (hi w),ih,letter,pop_shift]
  rfl

theorem follow_cons (d : Signals M F) (a w n : N M) (r : Real M) :
    follow F (cp a w) (S n) r = follow F w n (F a r) := by
  rw [follow_tail d,lo_cp,hi_cp]

end IU222FO.Decode
