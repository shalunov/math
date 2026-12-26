import IU311InternalRowCore

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 7800

variable {q d a f P : M.obj}

theorem residual_roster_pull {a p : M.obj} {n : N M} {W : M.obj → Prop} (ha : Small M a)
    (ad : M.sub a d) (r : FiniteRoster M a n p) (res : Residual M n.v M.empty W) :
    Residual M d M.empty (fun x => W (rosterEncode M n p (fixSlots M a x))) := by
  obtain ⟨G,gt,go⟩ := res
  obtain ⟨H,ho,he⟩ := map_exists M.omega (f:=fun i => rosterPull M d a n p (read M G i))
    (vRosterPull (V.const a) (Num.const n) (V.const p) ((V.const G).rd (V.root M)))
  refine ⟨H,⟨ho,fun j => ?_⟩,fun x hx pass => ?_⟩
  · rw [he _ j.ok]
    exact ⟨rosterPull_open ha ad r (gt.2 j).1,rosterPull_dense ad r (gt.2 j).2⟩
  · apply go _ ⟨rosterEncode_array r (restrict_array ad hx.1),empty_sub _⟩
    intro j
    exact (rosterPull_iff hx.1).mp (he _ j.ok ▸ pass j)

def IsSlotImage (M : Model.{u}) (a f A : M.obj) :=
  ∀ z, M.mem z A ↔ ∃ i, M.mem i a ∧ read M f i = z

theorem slot_image_exists (a f : M.obj) : ∃ A, IsSlotImage M a f A := by
  obtain ⟨A,h⟩ := IU823FO.replace a (f:=read M f) ((V.const f).rd (V.root M))
  exact ⟨A,fun z => (h z).trans (exists_congr fun _ => and_congr_right fun _ => eq_comm)⟩

theorem place_on_image {A x : M.obj} (loc : Locations M q a d f) (ims : IsSlotImage M a f A)
    (hx : ArrayOn M q x) :
    ArrayOn M A (place M d a f x) ∧
      ∀ i, M.mem i a → read M (place M d a f x) (read M f i) = read M x i := by
  have atI (i) (hi : M.mem i a) : read M (place M d a f x) (read M f i) = read M x i := by
    have put : M.atPair (place M d a f x) (read M f i) (read M x i) :=
      (place_iff loc hx _).mpr ⟨i,hi,rfl⟩
    apply pick_spec put
    intro y hy
    obtain ⟨j,hj,e⟩ := (place_iff loc hx _).mp hy
    obtain ⟨same,v⟩ := op_inj e
    have eq := loc.2.2.2.1 _ _ hi hj same
    exact v.trans (congrArg (read M x) eq.symm)
  refine ⟨⟨fun z => (place_iff loc hx z).trans ⟨?_,?_⟩,?_⟩,atI⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,(ims _).mpr ⟨i,hi,rfl⟩,by rw [atI _ hi]⟩
  · rintro ⟨j,hj,e⟩
    obtain ⟨i,hi,rfl⟩ := (ims j).mp hj
    exact ⟨_,hi,by rwa [atI _ hi] at e⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := (ims j).mp hj
    rw [atI _ hi]
    exact hx.2 _ (loc.2.1 _ hi)

theorem roster_of_slot_image {A p : M.obj} {n : N M} (loc : Locations M q a d f)
    (im : IsSlotImage M a f A) (r : FiniteRoster M a n p) :
    FiniteRoster M A n (rosterMapped M n p f) := by
  have e := (rosterMapped_spec n p f).2
  refine ⟨(rosterMapped_spec _ _ _).1,?_,?_⟩
  · intro i j hi hj same
    rw [e _ hi,e _ hj] at same
    exact r.inj _ _ hi hj (loc.2.2.2.1 _ _ ((r.range _).mpr ⟨i,hi,rfl⟩) ((r.range _).mpr ⟨j,hj,rfl⟩) same)
  · intro v
    refine (im v).trans ⟨?_,?_⟩
    · rintro ⟨i,hi,same⟩
      obtain ⟨k,hk,rfl⟩ := (r.range i).mp hi
      exact ⟨k,hk,(e _ hk).trans same⟩
    · rintro ⟨j,hj,eq⟩
      exact ⟨_,(r.range _).mpr ⟨j,hj,rfl⟩,(e _ hj).symm.trans eq⟩

/-- Pull a whole residual predicate along actual finite role placement
on the larger board, with no assumption of identical target slots. -/
theorem residual_place_pull {A : M.obj} {W : M.obj → Prop} (loc : Locations M q a d f)
    (im : IsSlotImage M a f A) (res : Residual M A M.empty W) :
    Residual M q M.empty (fun x => W (place M d a f x)) := by
  obtain ⟨n,p,r⟩ := finite_roster loc.1
  let s := rosterMapped M n p f
  have rr := roster_of_slot_image loc im r
  have sm := loc.1.image (f:=read M f) ((V.const f).rd (V.root M)) (b:=A) im
  have lifted := residual_roster_pull loc.1 loc.2.1 r (relabel_finite_residual sm rr res)
  refine lifted.mono fun x hx yes => ?_
  have pl := place_on_image loc im hx.1
  have eq : rosterEncode M n p (fixSlots M a x) = rosterEncode M n s (place M d a f x) := by
    apply On.ext (rosterEncode_spec _).1 (rosterEncode_spec _).1
    intro i hi
    rw [read_roster_pull r hi,(rosterEncode_spec _).2 i hi,(rosterMapped_spec _ _ _).2 i hi,
      pl.2 _ ((r.range _).mpr ⟨i,hi,rfl⟩)]
  rw [eq,roster_decode_encode rr pl.1] at yes
  exact yes

end IU311Internal

#print axioms IU311Internal.residual_place_pull
