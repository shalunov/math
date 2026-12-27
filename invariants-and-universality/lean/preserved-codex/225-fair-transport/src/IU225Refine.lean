import IU225Diffuse
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Shuffle
open IU225.Avoid IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {g p q r : M.obj} {i j k l b : N M}
variable {Γ : Type u} {A : Ctx M Γ}

def Inject (M : Model.{u}) (g : M.obj) :=
  ∀ i j : N M, val M g i = val M g j → i = j
def Wide (M : Model.{u}) (g : M.obj) (l b : N M) :=
  l ≤ b ∧ ∀ i, i < l → val M g i < b
def Completion (M : Model.{u}) (g : M.obj) (l b : N M) (p : M.obj) :=
  (∀ i, i < b → val M p i < b) ∧
  (∀ i j, i < b → j < b → val M p i = val M p j → i = j) ∧
  (∀ k, k < b → ∃ i, i < b ∧ val M p i = k) ∧
  ∀ i, i < l → val M p i = val M g i

theorem complete (a : Inject M g) (e : Wide M g l b) :
    ∃ p, Completion M g l b p := by
  apply D.ind (r:=fun n => Wide M g n b → ∃ p, Completion M g n b p) _ _ _ l e
  · unfold Wide Completion; fd
  · intro _
    obtain ⟨p,h⟩ := code (M:=M) (f:=fun i => i) (by fd)
    refine ⟨p,?_⟩; unfold Completion; rw [h]
    exact ⟨fun _ hi => hi,fun _ _ _ _ eq => eq,fun i hi => ⟨_,hi,rfl⟩,
      fun i hi => (lt0 i hi).elim⟩
  intro n ih u
  have nb := Sle.mp u.1
  obtain ⟨p,m,t,o,w⟩ := ih ⟨.inr nb,fun _ h => u.2 _ (trans h (IU823FO.next _))⟩
  let x := val M p n
  let y := val M g n
  have hx : x < b := m _ nb
  have hy : y < b := u.2 _ (IU823FO.next _)
  obtain ⟨s,d⟩ := code (M:=M) (f:=fun i => flipAt x y (val M p i)) (by unfold flipAt; fd)
  refine ⟨s,?_⟩; unfold Completion; rw [d]
  refine ⟨fun i hi => flip_closed (P:=fun x => x < b) hx hy (m i hi),?_,?_,?_⟩
  · intro i j hi hj eq
    exact t _ _ hi hj (by simpa only [flip_twice] using congrArg (flipAt x y) eq)
  · intro i hi
    obtain ⟨j,hj,f⟩ := o _ (flip_closed (P:=fun x => x < b) hx hy hi)
    exact ⟨j,hj,by dsimp only; rw [f,flip_twice]⟩
  · intro i hi
    rcases ltS.mp hi with rfl|v
    · exact flip_l _ _
    have k : val M p i ≠ x := fun h => ne_of_lt v (t _ _ (trans v nb) nb h)
    have z : val M p i ≠ y := fun h => ne_of_lt v (a _ _ ((w _ v).symm.trans h))
    dsimp only
    rw [flipAt,ite_eq_right k,ite_eq_right z,w i v]

def First (M : Model.{u}) (g : M.obj) (l b : N M) (p : M.obj) :=
  Completion M g l b p ∧
    ∀ q, Completion M g l b q → IU863.pack M p b ≤ IU863.pack M q b
theorem first_exists (a : Inject M g) (e : Wide M g l b) :
    ∃ p, First M g l b p := by
  let P := fun i => ∃ p, Completion M g l b p ∧ IU863.pack M p b = i
  obtain ⟨p,h⟩ := complete a e
  obtain ⟨k,⟨q,d,rfl⟩,t⟩ := least (P:=P) (by unfold P Completion IU863.pack; fx)
    ⟨_,p,h,rfl⟩
  exact ⟨q,d,fun z hz => (total _ _).resolve_right fun e => t _ e ⟨z,hz,rfl⟩⟩
theorem First.eq (h : First M g l b p) (t : First M g l b q) (u : i < b) :
    val M p i = val M q i :=
  IU863.pack_eq (anti (h.2 q t.1) (t.2 p h.1)) _ u

def half (i : N M) := lo (div2 i)
def drop (t n : N M) := iter t (fun _ i => half i) n
def digit (t i : N M) := hi (div2 (drop t i)) ≠ 0

theorem half_step : Step (M:=M) (fun _ i => half i) := by
  intro C D i j a u; unfold half div2 toggle; fx
theorem dropZ (t : N M) : drop t 0 = t := iter_zero _ half_step
theorem dropS (t i : N M) : drop t (S i) = half (drop t i) := iter_succ _ half_step _
theorem dropH (t i : N M) : drop t (S i) = drop (half t) i := by
  apply D.ind (r:=fun i => drop t (S i) = drop (half t) i) _ _ _ i
  · unfold drop half div2 toggle; fx
  · rw [dropS,dropZ,dropZ]
  · intro j h; rw [dropS t (S j),h,dropS]

theorem binary (x : M.obj) (n : N M) :
    ∀ q, ∃ t, t < powTwo n ∧ ∀ i, i < n → (digit t i ↔ Has x (plus q i)) := by
  apply D.ind (r:=fun n => ∀ q, ∃ t, t < powTwo n ∧
    ∀ i, i < n → (digit t i ↔ Has x (plus q i))) _ _ _ n
  · unfold digit drop half div2 toggle powTwo Has; fx
  · intro q
    exact ⟨0,by rw [power0]; exact IU823FO.next _,fun i h => (lt0 i h).elim⟩
  intro i ih q
  obtain ⟨t,h,k⟩ := ih (S q)
  have z := evlt h
  rw [powerS]
  by_cases u : Has x q
  · refine ⟨_,z,fun j hj => ?_⟩
    rcases casesN j with rfl|⟨j,rfl⟩
    · rw [digit,dropZ,div_odd,hi_cp,p0]; exact iff_of_true nz u
    · rw [digit,dropH,half,div_odd,lo_cp,ps,← sp]; exact k _ (ss.mp hj)
  · refine ⟨_,trans (IU823FO.next _) z,fun j hj => ?_⟩
    rcases casesN j with rfl|⟨j,rfl⟩
    · rw [digit,dropZ,div_even,hi_cp,p0]; exact iff_of_false (fun h => h rfl) u
    · rw [digit,dropH,half,div_even,lo_cp,ps,← sp]; exact k _ (ss.mp hj)

def Fill (M : Model.{u}) (g x : M.obj) (j l b t k : N M) :=
  ∃ p, First M g l b p ∧ ∃ i, i < b ∧ val M p i = k ∧
    ((i < l ∧ Has x (cp j i)) ∨ ∃ h, i = plus l h ∧ digit t h)

theorem fillD (g x : M.obj) {j l b t k : Γ → N M}
    (hj : Num A j) (hl : Num A l) (hb : Num A b) (ht : Num A t) (hk : Num A k) :
    D A (fun z => Fill M g x (j z) (l z) (b z) (t z) (k z)) := by
  unfold Fill First Completion IU863.pack digit drop half div2 toggle Has; fx

theorem expand (a : Inject M g) (e : Wide M g l b) (x : M.obj) (j : N M)
    (u : ∀ i, i < l → (Has r (val M g i) ↔ Has x (cp j i))) :
    ∃ t, t < powTwo (cut b l) ∧ ∀ k, k < b → (Has r k ↔ Fill M g x j l b t k) := by
  obtain ⟨p,h⟩ := first_exists a e
  let X := collect M fun i => Has r (val M p i)
  have xx : ∀ i, Has X i ↔ Has r (val M p i) :=
    collect_spec (P:=fun i => Has r (val M p i)) (by unfold Has; fd)
  obtain ⟨t,ht,d⟩ := binary X (cut b l) l
  have z : plus l (cut b l) = b := (comm _ _).trans (IU863.rem_spec e.1)
  refine ⟨t,ht,fun k hk => ⟨?_,?_⟩⟩
  · intro v
    obtain ⟨i,hi,rfl⟩ := h.1.2.2.1 _ hk
    refine ⟨p,h,i,hi,rfl,?_⟩
    rcases split_sum l (cut b l) i (by rwa [z]) with b|⟨m,w,rfl⟩
    · rw [h.1.2.2.2 _ b] at v
      exact .inl ⟨b,(u _ b).mp v⟩
    exact .inr ⟨_,rfl,(d _ w).mpr ((xx _).mpr v)⟩
  · rintro ⟨q,hq,i,hi,rfl,(⟨w,v⟩|⟨m,rfl,v⟩)⟩
    · rw [hq.1.2.2.2 _ w]; exact (u _ w).mpr v
    · rw [hq.eq h hi]
      have mlt := (split_lt m (cut b l)).resolve_right fun l0 =>
        nlt (ll (.inl z.symm) (monoR l l0)) hi
      exact (xx _).mp ((d _ mlt).mp v)
end IU225.Shuffle
