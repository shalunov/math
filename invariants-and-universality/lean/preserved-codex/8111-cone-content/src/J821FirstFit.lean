import J821Cylinders
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

open IU823FO.Machine (Smallest least)
variable {T : Fn M} {a b : Real M} {t : N M}

def firstFit (T : Fn M) (x : Real M) (j : N M) :=
  pick 0 (Smallest (fun m => InCyl x (trial T j m)))

theorem firstFitD (h : Inside T) (a : RV A x) (b : Num A i) :
    Num A (fun u => firstFit T (x u) (i u)) := by
  apply Num.pick
  let m := Num.norm (V.last A)
  let k := Num.norm (V.last A.up)
  apply D.and (inCylD a.up (trialD h b.up m))
  apply D.allN
  exact (k.lt m.up).imp (inCylD a.up.up (trialD h b.up.up k)).neg

theorem fit_min (h : Inside T) (d : guard T t a) (c : InCyl a (hi t)) :
    Smallest (fun m => InCyl a (trial T t m)) (firstFit T a t) := by
  obtain ⟨m,r⟩ := least (P:=fun i => InCyl a (trial T t i))
    (inCylD (RV.const _) (trialD h (Num.const _) (Num.norm (V.root M)))) (d c)
  rw [firstFit,pick_spec r (fun _ k => k.eq r)]
  exact r

theorem finite_bound {f : Fn M} (h : Inside f) (n : N M) :
    ∃ k, ∀ i, i < n → f i ≤ k := by
  apply D.ind (r:=fun n => ∃ k, ∀ i, i < n → f i ≤ k) _ _ _ n
  · obtain ⟨_,rfl⟩ := h.repr; fd
  · exact ⟨0,fun i e => (lt0 _ e).elim⟩
  · rintro i ⟨k,r⟩
    refine ⟨plus k (f i),fun j e => ?_⟩
    rcases ltS.mp e with rfl|l
    · exact leQ _ _
    · exact ll (r _ l) (leP _ _)

theorem fit_local (h : Inside T) (d : guard T t a) (c : InCyl a (hi t)) :
    ∃ k, ∀ b, Agree a b k → firstFit T b t = firstFit T a t := by
  let m := firstFit T a t
  have r := fit_min h d c
  obtain ⟨k,l⟩ := finite_bound (f:=fun i => lo (trial T t i))
    (graph_exists (trialD h (Num.const t) (Num.norm (V.root M))).lo) (S m)
  refine ⟨k,fun b e => ?_⟩
  have u : Smallest (fun i => InCyl b (trial T t i)) m := by
    refine ⟨r.1.transfer (e.mono (l _ (next _))),fun i hi bad => r.2 _ hi ?_⟩
    exact bad.transfer (fun j hj => (e.mono (l i (trans hi (next _))) j hj).symm)
  exact pick_spec u (fun _ r => r.eq u)

def key (n w : N M) := cp (cp n (lo w)) (hi w)
def chooseBlock (s : Fn M) (a : Real M) (n w : N M) := firstFit (onII s) a (key n w)
def ans (s : Fn M) (n w u : N M) := s (cp (cp n (lo w)) u)
def shift (s : Fn M) (a : Real M) (n w : N M) :=
  let u := chooseBlock s a n w
  let v := ans s n w u
  cp (cp (lo w) (cp u v)) (put (put (hi w) u) (lo v))
def st (s : Fn M) (a : Real M) := iter (cp 0 0) (shift s a)
def leftMove (s : Fn M) (a : Real M) (n : N M) := chooseBlock s a n (st s a n)
def rightMove (s : Fn M) (a : Real M) (n : N M) :=
  ans s n (st s a n) (leftMove s a n)

variable {s : Fn M}
theorem iiInside (h : Inside s) : Inside (onII s) :=
  graph_exists ((FnV.fixed h).call (Num.norm (V.root M))).lo

theorem chooseD (h : Inside s) (r : RV A x) (b : Num A i) (c : Num A j) :
    Num A (fun t => chooseBlock s (x t) (i t) (j t)) :=
  firstFitD (iiInside h) r ((b.cp c.lo).cp c.hi)
theorem ansD (h : Inside s) (b : Num A i) (c : Num A j) (d : Num A k) :
    Num A (fun t => ans s (i t) (j t) (k t)) :=
  (FnV.fixed h).call ((b.cp c.lo).cp d)
theorem shiftD (h : Inside s) (r : RV A x) (b : Num A i) (c : Num A j) :
    Num A (fun t => shift s (x t) (i t) (j t)) :=
  let u := chooseD h r b c
  let v := ansD h b c u
  (c.lo.cp (u.cp v)).cp ((c.hi.put u).put v.lo)
theorem shiftStep (h : Inside s) (a : Real M) : Step (shift s a) :=
  fun b c => shiftD h (RV.const _) b c
theorem stD (h : Inside s) (r : RV A x) (b : Num A i) :
    Num A (fun t => st s (x t) (i t)) :=
  Num.iter (s:=fun t => shift s (x t)) (Num.const _) b
    (shiftD h r.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))
theorem leftD (h : Inside s) (r : RV A x) (b : Num A i) :
    Num A (fun t => leftMove s (x t) (i t)) := chooseD h r b (stD h r b)
theorem rightD (h : Inside s) (r : RV A x) (b : Num A i) :
    Num A (fun t => rightMove s (x t) (i t)) := ansD h b (stD h r b) (leftD h r b)

end IU821FO

