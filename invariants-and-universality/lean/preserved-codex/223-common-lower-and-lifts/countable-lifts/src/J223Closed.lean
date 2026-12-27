import J223Path
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

/- A full event contains a positive closed set for the topology of
initial whole bands. This only needs countable choice of budget covers
and simultaneous typicality, both already available under internal AD. -/
def site (f : Fn M) (j t : N M) := lo (hi (hi (f (cp j t))))

def marked (f : Fn M) (r : M.obj) :=
  ∃ j : N M, lo (f j) = 1 ∧ ∀ t, t < lo (hi (f j)) →
    bit (row M r (site f j t).v) (lo (hi (hi (hi (f (cp j t)))))) =
      hi (hi (hi (hi (hi (f (cp j t))))))

def ident (M : Model.{u}) := array M M.omega (fun x => x)

theorem ident_at (h : M.mem i M.omega) : read M (ident M) i = i :=
  array_read (array_spec (V.root M)) h

theorem mark_spec {A₀ L U T X W : M.obj}
    (q : ∀ j : N M, M.mem j.v A₀ → Sites M M.omega U T j (val M L j)) (r : M.obj) :
    marked (packed M (ident M) A₀ L W U T X) r ↔
      ∃ j : N M, M.mem j.v A₀ ∧ Hit M U T X r j (val M L j) := by
  unfold marked site
  simp only [packed,lo_cp,hi_cp]
  constructor
  · rintro ⟨j,h,b⟩
    have a : M.mem j.v A₀ := by split at h; assumption; exact (nz h.symm).elim
    refine ⟨j,a,fun t ht => ?_⟩
    have e := (q j a).1 t ht
    have z := b t ht
    rw [ident_at e] at z
    simpa only [asN,e,dite_eq_left] using z
  rintro ⟨j,h,b⟩
  refine ⟨j,ite_eq_left h,fun t ht => ?_⟩
  have e := (q j h).1 t ht
  rw [ident_at e]
  simpa only [asN,e,dite_eq_left] using b t ht

theorem bound_sites (f : M.obj) (j n : N M) :
    ∃ b : N M, ∀ t, t < n → lo (site (val M f) j t) < b := by
  let Q := fun n : N M => ∃ b : N M, ∀ t, t < n → lo (site (val M f) j t) < b
  apply D.ind (r:=Q) (by unfold Q site; fu) ⟨0,fun t h => (lt0 _ h).elim⟩ _ n
  rintro k ⟨b,g⟩
  refine ⟨S (plus b (lo (site (val M f) j k))),fun t h => ltS.mpr ?_⟩
  rcases ltS.mp h with rfl|d
  · exact leQ _ _
  exact ll (le_of_lt (g t d)) (leP _ _)

theorem marked_closed (f : M.obj)
    (p : ∀ r, M.mem r K ↔ Rows M M.omega r ∧ ¬ marked (val M f) r) :
    ClosedBands M K := by
  intro z rz a
  refine (p _).mpr ⟨rz,?_⟩
  rintro ⟨j,h,u⟩
  obtain ⟨b,g⟩ := bound_sites f j (lo (hi (val M f j)))
  obtain ⟨r,hr,w⟩ := a b
  apply ((p _).mp hr).2
  refine ⟨j,h,fun t ht => ?_⟩
  rw [w _ (g t ht)]
  exact u t ht

theorem closed_inside (ad : AD M) (h : Typical M M.omega (fun t => M.mem t E)) :
    ∃ K, ClosedBands M K ∧ Positive M M.omega (fun z => M.mem z K) ∧ M.sub K E := by
  have i : ∀ x y, M.mem x M.omega → M.mem y M.omega →
      read M (ident M) x = read M (ident M) y → x = y := by
    intro x y hx hy
    rw [ident_at hx,ident_at hy]
    exact id
  obtain ⟨s,g⟩ := chosen_covers ad i (ident M) (fun _ t => M.mem t E)
    (by fo) (fun _ _ => h) 0
  let P := fun x r => marked (val M (read M s x)) r
  have small : Null M M.omega (fun t => ∀ x, M.mem x M.omega → P x t) := by
    intro k
    obtain ⟨A,L,W,U,T,X,e,b,u,_⟩ := g k
    rw [zp] at b
    refine ⟨A,L,W,U,T,X,⟨?_,b.2⟩,u,?_⟩
    · intro j hj
      have y := b.1 j hj
      exact ⟨le_of_lt (Sle.mp y.1),fun t ht => y.2 _ (ltS.mpr (le_of_lt ht))⟩
    intro r _ hr
    have v := hr _ k.ok
    unfold P at v
    rw [e] at v
    exact (mark_spec u r).mp v
  have d : D (base M).up (fun z => P z.1 z.2) := by
    unfold P marked site row
    cp223
  have p : ∃ x, M.mem x M.omega ∧ ¬ Typical M M.omega (P x) := by
    apply byContradiction
    intro e
    exact tpPos (countable_omega M) (simultaneous_of_ad ad (countable_omega M)
      (countable_omega M) P d (fun x hx => byContradiction (fun a => e ⟨x,hx,a⟩))) small
  obtain ⟨x,hx,y⟩ := p
  obtain ⟨K,w⟩ := event_set M.omega (E:=fun r => ¬ P x r) (by unfold P marked site row; cp223)
  refine ⟨K,marked_closed (read M s x) w,?_,?_⟩
  · intro n
    exact y (n.subset (fun r hr a => (w _).mpr ⟨hr,a⟩))
  intro r m
  obtain ⟨hr,v⟩ := (w _).mp m
  obtain ⟨A,L,W,U,T,X,e,_,u,f⟩ := g ⟨x,hx⟩
  apply byContradiction
  intro b
  apply v
  unfold P
  rw [e]
  exact (mark_spec u _).mpr (f x r hx (ident_at hx) hr b)

end IU223FO.Path
