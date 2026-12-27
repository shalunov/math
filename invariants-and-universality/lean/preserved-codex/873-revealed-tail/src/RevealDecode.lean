import RevealChart
/-! Least cutoff and explicit internal digit recursion. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IURevealed
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {x y z : Γ → Real M} {f g : Γ → M.obj}
variable {P G B : M.obj} {C : Real M} {m d r : N M}

open IU823FO.Machine (Smallest least)

def cutoff (P : M.obj) (r d : N M) (x y : Real M) (i : N M) :=
  pick 0 (Smallest (Tail P r d x y i))
theorem cutoffD (P : M.obj) (r d : N M) (u : RV A x) (v : RV A y) (a : Num A i) :
    Num A fun t => cutoff P r d (x t) (y t) (i t) := by
  apply Num.pick
  let n := Num.norm (V.last A)
  apply D.and (tailD _ _ _ u.up v.up a.up n)
  apply D.allN
  let j := Num.norm (V.last A.up)
  exact (j.lt n.up).imp (tailD _ _ _ u.up.up v.up.up a.up.up j).neg
theorem least_cutoff {x y : Real M} {i : N M} (e : Eventually P r d x y i) :
    Smallest (Tail P r d x y i) (cutoff P r d x y i) := by
  obtain ⟨k,t⟩ := least (P:=Tail P r d x y i)
    (tailD _ _ _ (RV.const _) (RV.const _) (Num.const _) (Num.norm (V.root M))) e
  rw [cutoff,pick_spec t (fun _ h => h.eq t)]
  exact t
theorem no_mistakes {x y : Real M} {i : N M} (e : Tail P r d x y i 0) :
    cutoff P r d x y i = 0 := by
  have h : Smallest (Tail P r d x y i) 0 := ⟨e,fun j v => (lt0 j v).elim⟩
  exact pick_spec h (fun _ t => t.eq h)

def encode (P : M.obj) (r d : N M) (x y : Real M) (i : N M) :=
  let k := cutoff P r d x y i
  cp i (cp k (priorWord r d x k))
theorem encodeD (P : M.obj) (r d : N M) (u : RV A x) (v : RV A y) (a : Num A i) :
    Num A fun t => encode P r d (x t) (y t) (i t) := by
  let c := cutoffD P r d u v a
  exact a.cp (c.cp (prefixD _ _ u c))

def predict (P : M.obj) (y : Real M) (i n w : N M) := pick 0 (Forecast P y i n w)
theorem predictD (P : M.obj) (u : RV A y) (a : Num A i) (b : Num A j) (c : Num A k) :
    Num A fun t => predict P (y t) (i t) (j t) (k t) := by
  apply Num.pick
  exact forecastD _ u.up a.up b.up c.up (Num.norm (V.last A))

def appendBits (w v d : N M) := iter w (fun j u => extend u (look v j)) d
theorem appendD (a : Num A i) (b : Num A j) (c : Num A k) :
    Num A fun t => appendBits (i t) (j t) (k t) := by
  let q := Num.norm (V.last A.up)
  exact Num.iter (s:=fun t p u => extend u (look (j t) p)) a c
    (q.lo.s.cp ((b.up.up.look (Num.norm (V.last A)).up).cp q.hi))
theorem appendStep (v : N M) : Step (fun i u => extend u (look v i)) :=
  fun i u => u.lo.s.cp (((Num.const v).look i).cp u.hi)

theorem append_block (r d n : N M) (x : Real M) :
    appendBits (priorWord r d x n) (block r d x n) d = priorWord r d x (S n) := by
  let w := priorWord r d x n
  let v := block r d x n
  let a := depth r d n
  have h (t : N M) : t ≤ d → appendBits w v t = Cyl x (plus a t) := by
    apply D.ind (r:=fun j => j ≤ d → appendBits w v j = Cyl x (plus a j)) _ _ _ t
    · let j := Num.norm (V.root M)
      exact (j.le (Num.const _)).imp ((appendD (Num.const _) (Num.const _) j).eq
        (cylD (RV.const _) ((Num.const _).add j)))
    · intro _
      rw [appendBits,iter_zero _ (appendStep _),p0];rfl
    intro j ih l
    have e := Sle.mp l
    rw [appendBits,iter_succ _ (appendStep _),ps,cyl_extend]
    change extend (appendBits w v j) (look v j) = _
    rw [ih (.inr e),show look v j = bit x (plus a j) from block_read r d x n j e]
  unfold priorWord; rw [depth_s]
  exact h d (refl _)

def advance (P : M.obj) (d : N M) (y : Real M) (i k t w : N M) :=
  appendBits w (predict P y i (plus k t) w) d
theorem advanceStep (P : M.obj) (d : N M) (y : Real M) (i k : N M) :
    Step (advance P d y i k) :=
  fun t w => appendD w (predictD P (RV.const _) (Num.const _) ((Num.const _).add t) w)
    (Num.const _)

/-- Read from the numeric index alone, even on a nonstandard depth. -/
def decode (P : M.obj) (d : N M) (y : Real M) (a t : N M) :=
  iter (hi (hi a)) (advance P d y (lo a) (lo (hi a))) t
theorem decodeD (P : M.obj) (d : N M) (u : RV A y) (a : Num A i) (t : Num A j) :
    Num A fun s => decode P d (y s) (i s) (j s) := by
  let w := Num.norm (V.last A.up)
  let n := a.hi.lo.up.up.add (Num.norm (V.last A)).up
  exact Num.iter (s:=fun s => advance P d (y s) (lo (i s)) (lo (hi (i s)))) a.hi.hi t
    (appendD w (predictD _ u.up.up a.lo.up.up n w) (Num.const _))
theorem decode_s (P : M.obj) (d : N M) (y : Real M) (a t : N M) :
    decode P d y a (S t) =
      advance P d y (lo a) (lo (hi a)) t (decode P d y a t) :=
  iter_succ _ (advanceStep _ _ _ _ _) _

theorem decode_prefix (h : Predictor P m r d) {x y : Real M} {i : N M}
    (e : Eventually P r d x y i) (t : N M) :
    decode P d y (encode P r d x y i) t =
      priorWord r d x (plus (cutoff P r d x y i) t) := by
  let k := cutoff P r d x y i
  let a := encode P r d x y i
  apply D.ind (r:=fun j => decode P d y a j = priorWord r d x (plus k j)) _ _ _ t
  · let j := Num.norm (V.root M)
    exact (decodeD P d (RV.const _) (Num.const _) j).eq
      (prefixD r d (RV.const _) ((Num.const k).add j))
  · rw [decode,iter_zero _ (advanceStep _ _ _ _ _),p0]
    simp only [a,encode,hi_cp];rfl
  intro j ih
  have v := (least_cutoff e).1 (plus k j) (leP _ _)
  have u : predict P y i (plus k j) (priorWord r d x (plus k j)) = block r d x (plus k j) :=
    pick_spec v (fun _ w => h.2 _ _ _ _ _ _ w v)
  have t₁ : lo a = i := lo_cp _ _
  have t₂ : lo (hi a) = k := by simp only [a,encode,hi_cp,lo_cp];rfl
  rw [decode_s,ih,t₁,t₂,advance,u,append_block,ps]
end IURevealed
