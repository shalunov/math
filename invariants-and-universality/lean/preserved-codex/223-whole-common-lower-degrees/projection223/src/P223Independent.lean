import P223Constants
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
variable {p e L T R q : M.obj}

/-- A route may send any input coordinate to any of the copies. -/
def route (M : Model.{u}) (p : M.obj) (f : M.obj → N M) (i : M.obj) :=
  addr M p (f i) i

theorem routing (hp : Emb M I p) {f : M.obj → N M} (d : Num (base M) f) :
    Into M I M.omega (route M p f) := by
  refine ⟨?_,fun _ _ => N.ok _,fun _ _ hi hj e => slot_inj hp hi hj (cp_inj (N.ext e)).2⟩
  unfold route addr slot
  apply Num.v
  exact d.cp (Num.norm ((V.const _).rd (V.root _)))

theorem route_at (hp : Emb M I p) (s : Factor M I a Y F) {f : M.obj → N M}
    (d : Num (base M) f) (n : N M) (e : ∀ i, M.mem i F → f i = n) :
    Typical M M.omega (fun t =>
      Output M I a Y (sel M I t (route M p f)) = Output M I a Y (copy M I p n t)) := by
  obtain ⟨h,G,_,k⟩ := s
  have u := routing hp d
  have v := into_copy hp n
  apply (typical_pair (pull u k) (pull v k)).imp
  rintro t _ ⟨b,z⟩
  apply b.trans
  refine Eq.trans ?_ z.symm
  apply congrArg (read M G)
  apply draw_congr
  intro i hi
  rw [sel_at u.1 _ (h.1 _ hi),sel_at v.1 _ (h.1 _ hi),route,e _ hi]

theorem disjoint_independent (ad : AD M) (s : Factor M I a Y F)
    (t : Factor M I a W G) (h : Disjoint M F G) :
    PairLaw M I a Y W := by
  intro p hp b
  let f := fun i => if M.mem i G then (1 : N M) else 0
  have d : Num (base M) f := by unfold f; fu
  have z := route_at hp s d 0 (fun i hi => ite_eq_right (h i hi))
  have w := route_at hp t d 1 (fun _ hi => ite_eq_left hi)
  refine (pull_iff (sections_of_ad M ad) (countable_omega M) (routing hp d)
    (P:=fun r => M.mem (pairOut M I a Y W r) b) ?_).symm.trans ?_
  · unfold pairOut Output route addr slot f
    repeat' first | with_reducible apply d_sel | cp223step
  apply eq_rates
  apply (typical_pair z w).imp
  rintro r _ ⟨l,k⟩
  unfold pairOut pairCopy
  rw [l,k]

theorem pair_alternatives (ad : AD M) (c : CountableIn M I)
    (y : OneOutput M I Y) (w : OneOutput M I W)
    (l : Matches M I a Y L R) (k : Matches M I a W K T)
    (hq : Emb M L q) (he : Emb M K e) :
    PairWith M I a Y W L R K T q e ↔ PairLaw M I a Y W := by
  have sec := sections_of_ad M ad
  refine ⟨fun v _ hp b => (v b).trans (pair_substitute sec y w l k hp hq he b).symm,?_⟩
  obtain ⟨p,hp⟩ := c
  exact fun v b => (v p hp b).trans (pair_substitute sec y w l k hp hq he b)

/-- Even when the output can compute strictly fewer than its essential
inputs, a family of disjoint least factors realizes the original joint
sample law on arbitrary quotient events. -/
theorem apart_samples (ad : AD M) (c : CountableIn M I) (f : Family M I J H)
    (s : Factors M I J a H S₀) (z : Apart M J S₀) : Samples M I J a H := by
  have sec := sections_of_ad M ad
  apply samples_of_joint ad sec c f
  intro p e hp he b
  let g := fun i => slot M e (owner M J S₀ i)
  have d : Num (base M) g := Num.norm ((V.const e).rd
    (d_owner (V.const _) (V.const _) (V.root _)))
  have u := routing hp d
  have v : Typical M M.omega (fun r => ∀ j, M.mem j J →
      Output M I a (read M H j) (sel M I r (scatter M J S₀ p e)) =
        Output M I a (read M H j) (copy M I p (slot M e j) r)) := by
    apply simultaneous_of_ad ad (countable_omega M) (J:=J) ⟨e,he⟩
    · unfold Output slot
      repeat' first | with_reducible apply d_sel | with_reducible apply d_scatter | cp223step
    intro j hj
    exact route_at hp (s.2 _ hj).1 d _ (fun i hi => by unfold g; rw [owner_eq z hj hi])
  have y : D (base M) (fun r =>
      M.mem (vector M I J a H (sel M I r (scatter M J S₀ p e))) b) := by
    repeat' first | with_reducible apply d_sel | with_reducible apply d_scatter | cp223step
  refine (pull_iff sec (countable_omega M) u (P:=fun r => M.mem (vector M I J a H r) b)
    y).symm.trans (eq_rates (v.imp ?_))
  intro r _ h
  apply iff_of_eq
  apply congrArg (fun t => M.mem t b)
  apply M.ext
  intro t
  change M.mem t (vector M I J a H (sel M I r (scatter M J S₀ p e))) ↔ _
  have k := (typed f a (sel M I r (scatter M J S₀ p e))).1
  rw [k t,product_spec]
  apply exists_congr
  intro j
  exact and_congr_right (fun hj => by rw [vector_at hj,h j hj])

theorem pair_avoids (ad : AD M) (c : CountableIn M I) (y : OneOutput M I Y)
    (w : OneOutput M I W) (h : PairLaw M I a Y W) :
    Typical M I (fun r => Avoid M I a W (Output M I a Y r) (Output M I a W r)) := by
  obtain ⟨p,hp⟩ := c
  obtain ⟨b,u⟩ := sep (M.power (M.power (degreeSpace M))) (p:=fun z =>
    ∃ d e, z = M.ordered d e ∧ Avoid M I a W d e)
    (by unfold Avoid Known Positive Output; cp223)
  have v := (avoid_copy ad (sections_of_ad M ad) hp y W a).imp
    (P:=fun r => M.mem (pairCopy M I a Y W p r) b)
    (fun _ _ v => (u _).mpr ⟨pair_space (y _ (draw_degrees _ _ _ _))
      (w _ (draw_degrees _ _ _ _)),_,_,rfl,v⟩)
  apply ((h p hp b).mpr v).imp
  intro r _ k
  obtain ⟨d,e,q,l⟩ := ((u _).mp k).2
  unfold pairOut at q
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) q
  exact l

end IU223FO.Project
