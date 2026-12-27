import IU862BitGraph
import IU862NativeZF
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge.Partial
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4600000
set_option maxRecDepth 6500
open IU822Internal.Oracle

/-- A terminating certificate checker for a possibly partial relation.
The input and its certificate use the native arithmetic pairing. -/
def SD (o : Fn M) (P : N M → Prop) :=
  ∃ t : Fn M, Computes o t ∧ ∀ i, P i ↔ ∃ w, t (cp i w) = 0

variable {o f g : Fn M} {P Q : N M → Prop}

theorem SD.congr (h : SD o P) (e : ∀ i, P i ↔ Q i) : SD o Q :=
  (show P = Q from funext fun i => propext (e i)) ▸ h

theorem SD.test (h : Computes o f) (e : ∀ i, P i ↔ f i = 0) : SD o P := by
  refine ⟨_,h.ap Computes.ident.left,fun i => ?_⟩
  simp only [lo_cp,e i]
  exact ⟨fun a => ⟨0,a⟩,fun a => a.choose_spec⟩

theorem SD.eq (h : Computes o f) (k : Computes o g) :
    SD o (fun i => f i = g i) := by
  refine SD.test (h.iflt k (Computes.kon 1)
    (k.iflt h (Computes.kon 1) (Computes.kon 0))) ?_
  intro i
  have one : (1 : N M) ≠ 0 := sn _
  rcases total (f i) (g i) with (r|r)|r
  · simp only [r,ir,ite_false]
  · simp [r,ne_of_lt r,one]
  · simp [r,(ne_of_lt r).symm,one]

theorem SD.ne (h : Computes o f) (k : Computes o g) :
    SD o (fun i => f i ≠ g i) := by
  refine SD.test (h.iflt k (Computes.kon 0)
    (k.iflt h (Computes.kon 0) (Computes.kon 1))) ?_
  intro i
  have one : (1 : N M) ≠ 0 := sn _
  rcases total (f i) (g i) with (r|r)|r
  · simp [r,ir,one]
  · simp [r,ne_of_lt r]
  · simp [r,(ne_of_lt r).symm]

theorem SD.and (p : SD o P) (q : SD o Q) : SD o (fun i => P i ∧ Q i) := by
  obtain ⟨t,d,e⟩ := p
  obtain ⟨u,b,c⟩ := q
  have x : Computes o (fun i => i) := Computes.ident
  refine ⟨_,(d.ap (x.left.pair x.right.left)).ifz
    (b.ap (x.left.pair x.right.right)) (Computes.kon 1),fun i => ?_⟩
  simp only [e,c,lo_cp,hi_cp]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨z,hz⟩⟩
    exact ⟨cp a z,by rw [lo_cp,hi_cp,ite_eq_left ha,hz]⟩
  · rintro ⟨a,ha⟩
    split at ha
    · exact ⟨⟨lo a,by assumption⟩,⟨hi a,ha⟩⟩
    · exact (sn _ ha).elim

theorem SD.ex {R : N M → N M → Prop} (p : SD o (fun i => R (lo i) (hi i))) :
    SD o (fun i => ∃ j, R i j) := by
  obtain ⟨t,d,e⟩ := p
  have x : Computes o (fun i => i) := Computes.ident
  refine ⟨_,d.ap ((x.left.pair x.right.left).pair x.right.right),fun i => ?_⟩
  simp only [lo_cp,hi_cp]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨a,ha⟩ := (e (cp i j)).mp (by simpa only [lo_cp,hi_cp] using hj)
    exact ⟨cp j a,by rwa [lo_cp,hi_cp]⟩
  · rintro ⟨a,ha⟩
    exact ⟨lo a,by simpa only [lo_cp,hi_cp] using (e (cp i (lo a))).mpr ⟨hi a,ha⟩⟩

theorem find (h : Computes o f) (e : ∀ i, ∃ j, f (cp i j) = 0) :
    ∃ b : Fn M, Computes o b ∧ ∀ i, f (cp i (b i)) = 0 := by
  have ex (i : N M) := Machine.least (P:=fun j => f (cp i j) = 0)
    (((FnV.fixed h.1).call ((Num.const i).cp (Num.norm (V.root M)))).eq (Num.const 0)) (e i)
  let b := fun i => (ex i).choose
  exact ⟨b,h.search (fun i => (ex i).choose_spec),fun i => (ex i).choose_spec.1⟩

theorem table_for (h : Computes o f) (n : N M) (e : ∀ i, i < n → ∃ j, f (cp i j) = 0) :
    ∃ w : N M, ∀ i, i < n → f (cp i (look w i)) = 0 := by
  have t := Computes.ident.left.iflt (Computes.kon n) h (Computes.kon 0)
  have b (i : N M) : ∃ j, (if lo (cp i j) < n then f (cp i j) else 0) = 0 := by
    simp only [lo_cp]
    by_cases l : i < n
    · obtain ⟨j,hj⟩ := e i l
      exact ⟨j,by rwa [ite_eq_left l]⟩
    · exact ⟨0,ite_eq_right l⟩
  obtain ⟨g,d,a⟩ := find t b
  refine ⟨tab n g,fun i hi => ?_⟩
  rw [look_tab d.1 hi]
  simpa only [lo_cp,ite_eq_left hi] using a i

def foldCheck (f : Fn M) (i j z : N M) := if z = 0 then f (cp i j) else z

theorem checkStep (h : Inside f) (i : N M) : Step (foldCheck f i) := by
  intro Γ A j z dj dz
  exact Num.cond (dz.eq (Num.const 0)) ((FnV.fixed h).call ((Num.const i).cp dj)) dz

theorem check_all (h : Inside f) (i n : N M) :
    iter 0 (foldCheck f i) n = 0 ↔ ∀ j, j < n → f (cp i j) = 0 := by
  apply D.ind (r:=fun k => iter 0 (foldCheck f i) k = 0 ↔ ∀ j, j < k → f (cp i j) = 0) _ _ _ n
  · let x := Num.norm (V.root M)
    apply D.iff
    · exact (Num.iter (s:=fun _ => foldCheck f i) (Num.const 0) x
        (checkStep h i (Num.norm (V.last _).up) (Num.norm (V.last _)))).eq (Num.const 0)
    · apply D.allN
      let j := Num.norm (V.last (base M))
      exact (j.lt x.up).imp (((FnV.fixed h).call ((Num.const i).cp j)).eq (Num.const 0))
  · exact ⟨fun _ j e => (lt0 j e).elim,fun _ => iter_zero _ (checkStep h i)⟩
  · intro k ih
    rw [iter_succ _ (checkStep h i),foldCheck]
    split
    · rename_i z
      exact ⟨fun e j l => (ltS.mp l).elim (fun a => a.symm ▸ e) (ih.mp z j),
        fun g => g k (IU823FO.next _)⟩
    · rename_i z
      exact ⟨fun e => (z e).elim,fun g => ih.mpr (fun j l => g j (ltS.mpr (.inr l)))⟩

theorem bounded_test (h : Computes o f) (l : Computes o g) :
    SD o (fun i => ∀ j, j < g i → f (cp i j) = 0) := by
  have x : Computes o (fun i => i) := Computes.ident
  have loop := l.loop (s:=foldCheck f) (Computes.kon 0)
    (x.right.right.ifz (h.ap (x.left.pair x.right.left)) x.right.right)
  exact SD.test loop fun i => (check_all h.1 i (g i)).symm

theorem SD.all {R : N M → N M → Prop} (l : Computes o g)
    (p : SD o (fun i => R (lo i) (hi i))) : SD o (fun i => ∀ j, j < g i → R i j) := by
  obtain ⟨t,d,e⟩ := p
  have x : Computes o (fun i => i) := Computes.ident
  have chk := bounded_test (d.ap ((x.left.left.pair x.right).pair
    (x.left.right.look x.right))) (l.ap x.left)
  have s : SD o (fun i => ∃ w, ∀ j, j < g i → t (cp (cp i j) (look w j)) = 0) := by
    apply SD.ex
    exact chk.congr fun i => by simp only [lo_cp,hi_cp]
  apply s.congr
  intro i
  have rr (j : N M) : R i j ↔ ∃ w, t (cp (cp i j) w) = 0 := by
    simpa only [lo_cp,hi_cp] using e (cp i j)
  constructor
  · rintro ⟨w,h⟩ j l'
    exact (rr j).mpr ⟨look w j,h j l'⟩
  · intro h
    have inp := d.ap (((Computes.kon i).pair x.left).pair x.right)
    have ex (j : N M) (hj : j < g i) : ∃ w, t (cp (cp i (lo (cp j w))) (hi (cp j w))) = 0 := by
      simpa only [lo_cp, hi_cp] using (rr j).mp (h j hj)
    obtain ⟨w,hw⟩ := table_for inp (g i) ex
    exact ⟨w,fun j hj => by simpa only [lo_cp,hi_cp] using hw j hj⟩

end IU862.Native.Bridge.Partial
end
