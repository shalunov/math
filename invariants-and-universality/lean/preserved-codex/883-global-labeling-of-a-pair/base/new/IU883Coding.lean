import IU883Blocks
open IU16410 IU823FO IU622F IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU883
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

def advanceCut (a : Real M) (_ n : N M) := lo (lo (block a n))
def pos (a : Real M) := iter 0 (advanceCut a)

theorem pos_step (a : Real M) : Step (advanceCut a) :=
  fun _ n => (numBlock a n).lo.lo
theorem pos_num (a : Real M) (x : Num A i) : Num A (fun t => pos a (i t)) :=
  Num.iter (s:=fun _ => advanceCut a) (Num.const _) x (pos_step a (by fo) (by fo))
theorem pos_zero (a : Real M) : pos a 0 = 0 := iter_zero _ (pos_step a)
theorem pos_next (a : Real M) (n : N M) :
    pos a (S n) = lo (lo (block a (pos a n))) := iter_succ _ (pos_step a) _
theorem increasing {a : Real M} (d : DenseAt 1 a) (n : N M) : pos a n < pos a (S n) := by
  rw [pos_next]; exact (ready d _).1.1

theorem pos_mono {a : Real M} (d : DenseAt 1 a) {n m : N M} (h : n ≤ m) :
    pos a n ≤ pos a m := by
  apply D.ind (r:=fun m => n ≤ m → pos a n ≤ pos a m) _ _ _ m h
  · exact ((Num.const _).le (Num.norm (V.root M))).imp
      ((Num.const _).le (pos_num a (Num.norm (V.root _))))
  · intro t; rw [anti t (zle _)]; exact refl _
  · intro j ih t
    rcases t with e|e
    · rw [e]; exact refl _
    · exact ll (ih (ltS.mp e)) (.inr (increasing d _))

theorem pos_size {a : Real M} (d : DenseAt 1 a) (n : N M) : n ≤ pos a n := by
  apply D.ind (r:=fun n => n ≤ pos a n) _ (zle _) _ n
  · exact (Num.norm (V.root _)).le (pos_num a (Num.norm (V.root _)))
  · intro j ih; exact Sle.mpr (llt ih (increasing d j))

def stage (a : Real M) (i : N M) := IU622F.least (fun n => i < pos a (S n))

theorem stage_num (a : Real M) (x : Num A i) : Num A (fun t => stage a (i t)) :=
  numLeast (p:=fun t n => i t < pos a (S n))
    (x.up.lt (pos_num a (Num.norm (V.last _)).s))

theorem bracket {a : Real M} (d : DenseAt 1 a) (i : N M) :
    pos a (stage a i) ≤ i ∧ i < pos a (S (stage a i)) := by
  have r := least_spec (P:=fun n => i < pos a (S n))
    ((Num.const _).lt (pos_num a (Num.norm (V.root M)).s))
    ⟨i,tll (next i) (pos_size d _)⟩
  refine ⟨?_,r.1⟩
  rcases casesN (stage a i) with h|⟨k,h⟩
  · rw [h,pos_zero]; exact zle _
  · rw [h]
    exact (total _ _).resolve_right (r.2 k (by change k < stage a i; rw [h]; exact next _))

theorem stage_ge {a : Real M} (d : DenseAt 1 a) {n i : N M} (h : pos a n ≤ i) :
    n ≤ stage a i := (total _ _).resolve_right (fun e =>
      nlt (ll (pos_mono d (Sle.mpr e)) h) (bracket d i).2)

theorem stage_eq {a : Real M} (d : DenseAt 1 a) {n i : N M} (h : pos a n ≤ i)
    (k : i < pos a (S n)) : stage a i = n :=
  anti ((total _ _).resolve_right fun e =>
    nlt (ll (pos_mono d (Sle.mpr e)) (bracket d i).1) k) (stage_ge d h)

def sideWord (a : Real M) (n b : N M) :=
  if b = 0 then lo (block a (pos a n)) else hi (block a (pos a n))

def letters (a x : Real M) (i : N M) :=
  look (sideWord a (stage a i) (bit x (stage a i))) i
def embed (a x : Real M) := tape (letters a x)
def decode (a z : Real M) := tape fun n => bit z (pos a n)

theorem side_num (a : Real M) (x : Num A i) (y : Num A j) :
    Num A (fun t => sideWord a (i t) (j t)) :=
  Num.cond (y.eq (Num.const _)) (numBlock a (pos_num a x)).lo (numBlock a (pos_num a x)).hi

theorem letters_v (a : Real M) {x : Γ → Real M} (e : RV A x) :
    FnV A (fun t => letters a (x t)) := by
  have z := Num.norm (V.last A)
  have i := stage_num a z
  exact (side_num a i (e.bit.up.call i)).look z

theorem embed_v (a : Real M) {x : Γ → Real M} (e : RV A x) :
    RV A (fun t => embed a (x t)) := (letters_v a e).tape

theorem decode_v (a : Real M) {x : Γ → Real M} (e : RV A x) :
    RV A (fun t => decode a (x t)) :=
  FnV.tape (t:=fun t n => bit (x t) (pos a n)) (e.bit.up.call (pos_num a (Num.norm (V.last _))))

theorem read_embed (a x : Real M) (i : N M) :
    bit (embed a x) i = bool (look (sideWord a (stage a i) (bit x (stage a i))) i) :=
  ((letters_v a (RV.const (A:=base M) x)).internal M.empty).bit_tape i

theorem read_decode (a z : Real M) (n : N M) : bit (decode a z) n = bit z (pos a n) := by
  have h : Inside (fun n => bit z (pos a n)) :=
    graph_exists ((RV.const z).bit.call (pos_num a (Num.norm (V.root M))))
  exact (h.bit_tape n).trans (bit_bool _ _)

theorem marker {a : Real M} (d : DenseAt 1 a) (x : Real M) (n : N M) :
    bit (embed a x) (pos a n) = bit x n := by
  obtain ⟨_,_,h,k⟩ := (ready d (pos a n)).1
  rw [read_embed,stage_eq d (refl _) (increasing d n),sideWord]
  unfold bit
  split <;> simp [h,k,nz]

theorem left_inv {a : Real M} (d : DenseAt 1 a) (x : Real M) : decode a (embed a x) = x :=
  Real.by_bit fun n => (read_decode _ _ n).trans (marker d x n)

theorem tail {a : Real M} (d : DenseAt 1 a) {x y : Real M} (h : E0 x y) :
    E0 (embed a x) (embed a y) := by
  obtain ⟨n,e⟩ := h
  refine ⟨pos a n,fun i l => ?_⟩
  rw [read_embed,read_embed,e _ (stage_ge d l)]

theorem reflect {a : Real M} (d : DenseAt 1 a) {x y : Real M}
    (h : E0 (embed a x) (embed a y)) : E0 x y := by
  obtain ⟨n,e⟩ := h
  refine ⟨n,fun i l => ?_⟩
  exact (marker d x i).symm.trans ((e _ (ll l (pos_size d _))).trans (marker d y i))


theorem side_size {a : Real M} (d : DenseAt 1 a) (n b : N M) :
    lo (sideWord a n b) = pos a (S n) := by
  rw [pos_next,sideWord]
  split
  · rfl
  · exact (ready d _).2.1.symm

theorem fits_block {a : Real M} (d : DenseAt 1 a) {x z : Real M} {n : N M}
    (e : ∀ i, pos a n ≤ i → bit z i = bit (embed a x) i) :
    Cylinder (put (headWord z (pos a n)) (sideWord a n (bit x n))) z := by
  intro i h
  rw [look_put h]
  rw [span_put (by rw [prefix_len,side_size d]; exact increasing d _),side_size d] at h
  rw [prefix_len]
  rcases split_lt i (pos a n) with l|l
  · rw [ite_eq_left l,prefix_read _ l,bit_bool]
  · rw [ite_eq_right (nlt l),e _ l,read_embed,stage_eq d l h]

theorem narrow {x : Real M} {w u : N M} (r : Pre w u) (h : Cylinder u x) : Cylinder w x := by
  intro i hi
  rw [r.2 _ hi]; exact h _ (tll hi r.1)

theorem pair_test {a : Real M} (d : DenseAt 1 a) {x y : Real M} {n j : N M}
    (h : j ≤ pos a n) (k : bit x n ≠ bit y n) (z t : Real M) :
    Box a j (headWord z (pos a n)) (headWord t (pos a n))
      (sideWord a n (bit x n)) (sideWord a n (bit y n)) := by
  have u := (meets d h z t).1
  have v := (meets d h t z).2
  simp only [lo_cp,hi_cp] at u v
  unfold sideWord
  unfold bit at k ⊢
  by_cases ex : M.mem n.v x.v <;> by_cases ey : M.mem n.v y.v <;>
    simp [ex,ey,nz] at k ⊢
  · exact v
  · exact u

/-- Any two distinct tail classes map into the generic relation, even
after independent internal finite modifications, in the indicated order. -/
theorem full_hit {a : Real M} (d : DenseAt 1 a) {x y z t : Real M} (h : ¬ E0 x y)
    (e : E0 z (embed a x)) (f : E0 t (embed a y)) : Hit a z t := by
  obtain ⟨u,r⟩ := e
  obtain ⟨v,s⟩ := f
  intro j
  let m := plus j (plus u v)
  have g : ∃ n, m ≤ n ∧ bit x n ≠ bit y n := by
    apply byContradiction
    intro bad
    exact h ⟨m,fun n l => byContradiction (fun k => bad ⟨n,l,k⟩)⟩
  obtain ⟨n,l,k⟩ := g
  have b := ll l (pos_size d n)
  obtain ⟨w,hw,c,o⟩ := pair_test d (ll (leP j (plus u v)) b) k z t
  have a' := ll (leQ j (plus u v)) b
  refine ⟨w,hw,narrow c (fits_block d ?_),narrow o (fits_block d ?_)⟩
  · exact fun i q => r _ (ll (leP u v) (ll a' q))
  · exact fun i q => s _ (ll (leQ u v) (ll a' q))

theorem reduces {a : Real M} (d : DenseAt 1 a)
    (k : ∀ x y : Real M, Hit a x y → ¬ TLe y x) (x y : Real M) :
    E0 x y ↔ degree (embed a x) = degree (embed a y) := by
  constructor
  · intro h
    have t := tail d h
    exact (degree_eq _ _).mpr ⟨t.le,t.symm.le⟩
  · intro h
    exact byContradiction fun e => k _ _ (full_hit d e (E0.refl _) (E0.refl _))
      ((degree_eq _ _).mp h).2

end IU883
