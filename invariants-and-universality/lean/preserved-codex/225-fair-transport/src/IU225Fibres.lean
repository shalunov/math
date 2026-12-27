import IU225Weave
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Shuffle
open IU225.Avoid IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {a t U d : M.obj} {x y i j : N M} {Γ : Type u} {C : Ctx M Γ}
variable {A B : ListCode M}

/-- Only the hypotheses in the ordered product transport problem. -/
structure Routing (A B : ListCode M) (U d : M.obj) : Prop where
  sub : ∀ i : N M, Has U i → A.Pos i
  maps : ∀ i : N M, Has U i → B.Pos (val M d i)
  legal : ∀ i : N M, Has U i → Legal A B (lo i) (lo (val M d i))
  onto : ∀ y, B.Pos y → ∃ i, Fibre U d y i
  finite : ∀ y, B.Pos y → Small (Fibre U d y)

def Segment (M : Model.{u}) (a t : M.obj) (n m : N M) (f : M.obj) :=
  (∀ i, i < m → Has a (val M f i) ∧ val M t (val M f i) < n) ∧
  (∀ i j, i < m → j < m → val M f i = val M f j → i = j) ∧
  (∀ x, Has a x → val M t x < n → ∃ i, i < m ∧ val M f i = x)

theorem countSmall (h : Small (M:=M) (fun x => Has a x)) : ∃ m, Count a m := by
  obtain ⟨n,t,le,inj⟩ := h
  have ex (n : N M) : ∃ m f, Segment M a t n m f := by
    apply D.ind (r:=fun n => ∃ m f, Segment M a t n m f) _ _ _ n
    · unfold Segment Has; fd
    · exact ⟨0,M.empty,fun _ h => (lt0 _ h).elim,fun _ _ h => (lt0 _ h).elim,
        fun _ _ v => (lt0 _ v).elim⟩
    rintro n ⟨m,f,u,v,l⟩
    by_cases q : ∃ x, Has a x ∧ val M t x = n
    · obtain ⟨x,hx,e⟩ := q
      obtain ⟨g,k⟩ := code (M:=M) (f:=fun i => if i = m then x else val M f i) (by fd)
      have new : val M g m = x := by rw [k]; exact ite_eq_left rfl
      have old (i) (hi : i < m) : val M g i = val M f i := by
        rw [k]; exact ite_eq_right (ne_of_lt hi)
      have ne (j) (hj : j < m) : val M g j ≠ val M g m := by
        rw [old _ hj,new]
        intro w
        exact ne_of_lt (u j hj).2 ((congrArg (val M t) w).trans e)
      refine ⟨S m,g,?_,?_,?_⟩
      · intro i hi
        rcases ltS.mp hi with rfl|z
        · rw [new,e]; exact ⟨hx,IU823FO.next _⟩
        · rw [old _ z]
          exact ⟨(u _ z).1,ltS.mpr (.inr (u _ z).2)⟩
      · intro i j hi hj w
        rcases ltS.mp hi with rfl|p
        · rcases ltS.mp hj with rfl|r
          · rfl
          · exact (ne _ r w.symm).elim
        rcases ltS.mp hj with rfl|r
        · exact (ne _ p w).elim
        rw [old _ p,old _ r] at w
        exact v _ _ p r w
      · intro y hy z
        rcases ltS.mp z with r|r
        · exact ⟨_,IU823FO.next _,new.trans (inj _ _ hx hy (e.trans r.symm))⟩
        obtain ⟨i,hi,rfl⟩ := l y hy r
        exact ⟨i,ltS.mpr (.inr hi),old i hi⟩
    exact ⟨m,f,fun i hi => ⟨(u i hi).1,ltS.mpr (.inr (u i hi).2)⟩,v,
      fun x hx z => l x hx ((ltS.mp z).resolve_left (fun e => q ⟨x,hx,e⟩))⟩
  obtain ⟨m,f,u,v,l⟩ := ex n
  exact ⟨m,f,fun _ h => (u _ h).1,v,fun x hx => l x hx (le x hx)⟩

def bundle (U d : M.obj) (y : N M) := collect M (Fibre U d y)
def width (U d : M.obj) (y : N M) := pick 0 (Count (bundle U d y))
def place (U d : M.obj) (y x : N M) := rank (bundle U d y) (width U d y) x
theorem bundle_iff : Has (bundle U d y) x ↔ Fibre U d y x :=
  collect_spec (P:=Fibre U d y) (by unfold Fibre Has; fd) _
theorem bundleV (U d : M.obj) {y : Γ → N M} (h : Num C y) :
    V C (fun z => bundle U d (y z)) := by
  unfold bundle collect; apply V.pick (V.const _); unfold Fibre Has; fd
theorem widthN (U d : M.obj) {y : Γ → N M} (h : Num C y) :
    Num C (fun z => width U d (y z)) := by
  unfold width; apply Num.pick; unfold Count Lists Has
  repeat' first | with_reducible apply bundleV | fo4
theorem placeN (U d : M.obj) {y x : Γ → N M} (h : Num C y) (u : Num C x) :
    Num C (fun z => place U d (y z) (x z)) :=
  rank_def (bundleV _ _ h) (widthN _ _ h) u

theorem counted (h : Routing A B U d) (hy : B.Pos y) :
    Count (bundle U d y) (width U d y) := by
  have e : (fun x => Has (bundle U d y) x) = Fibre U d y :=
    funext fun _ => propext bundle_iff
  obtain ⟨n,t⟩ := countSmall (a:=bundle U d y) (by rw [e]; exact h.finite _ hy)
  rwa [width,pick_spec t (fun _ u => count_unique u t)]
theorem nonzero (h : Routing A B U d) (hy : B.Pos y) : 0 < width U d y := by
  obtain ⟨x,hx⟩ := h.onto _ hy
  exact llt (zle _) (rank_lt (counted h hy) (bundle_iff.mpr hx))

def send (U d : M.obj) (x k : N M) :=
  let y := val M d x
  cp y (addr (width U d y) (place U d y x) k)

theorem sendD (U d : M.obj) {x k : Γ → N M} (a : Num C x) (b : Num C k) :
    Num C (fun z => send U d (x z) (k z)) := by
  unfold send
  repeat' first | with_reducible apply addrN | with_reducible apply widthN
                | with_reducible apply placeN | fo4

theorem send_inj (m : Routing A B U d) (hx : Has U x) (hy : Has U y)
    (e : send U d x i = send U d y j) : x = y ∧ i = j := by
  have a := counted m (m.maps _ hx)
  obtain ⟨l,k⟩ := cp_inj e
  rw [← l] at k
  have u := bundle_iff (U:=U) (d:=d) (y:=val M d x) (x:=x) |>.mpr ⟨hx,rfl⟩
  have v := bundle_iff (U:=U) (d:=d) (y:=val M d x) (x:=y) |>.mpr ⟨hy,l.symm⟩
  have eq := addr_inj (rank_lt a u) (rank_lt a v) k
  exact ⟨rank_inj a u v eq.1,eq.2⟩

theorem send_onto (m : Routing A B U d) (hy : B.Pos y) (i : N M) :
    ∃ x j, Has U x ∧ send U d x j = cp y i := by
  obtain ⟨k,j,h,rfl⟩ := addr_onto (nonzero m hy) i
  obtain ⟨x,u,v⟩ := rank_onto (counted m hy) h
  obtain ⟨hx,e⟩ := bundle_iff.mp u
  exact ⟨x,j,hx,by rw [send]; simp only [e,place,v]⟩
end IU225.Shuffle
