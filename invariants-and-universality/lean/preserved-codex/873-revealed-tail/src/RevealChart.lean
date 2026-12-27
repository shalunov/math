import J821Sum
/-! An initial r-bit word followed by d-bit digits. The observation is
the J821 graph on reals. A tag i is the discrete part of the observation. -/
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

def depth (r d n : N M) := iter r (fun _ w => plus w d) n
theorem depthD (r d : N M) (n : Num A i) : Num A fun t => depth r d (i t) :=
  Num.iter (s:=fun _ _ w => plus w d) (Num.const _) n
    ((Num.norm (V.last _)).add (Num.const _))
theorem depth_s (r d n : N M) : depth r d (S n) = plus (depth r d n) d :=
  iter_succ r (s:=fun _ w => plus w d) (fun _ w => w.add (Num.const _)) n
theorem depth_zero (r d : N M) : depth r d 0 = r :=
  iter_zero r (s:=fun _ w => plus w d) (fun _ w => w.add (Num.const _))
theorem depth_ge (r : N M) (h : 0 < d) (n : N M) : n ≤ depth r d n := by
  apply D.ind (r:=fun u => u ≤ depth r d u) _ (zle _) _ n
  · let v := Num.norm (V.root M)
    exact v.le (depthD _ _ v)
  intro j l
  rw [depth_s,Sle]
  exact llt l (by simpa only [p0] using strictR (depth r d j) h)

def priorWord (r d : N M) (x : Real M) (n : N M) := Cyl x (depth r d n)
def block (r d : N M) (x : Real M) (n : N M) :=
  tab d fun j => bit x (plus (depth r d n) j)
theorem prefixD (r d : N M) (u : RV A x) (v : Num A i) :
    Num A fun t => priorWord r d (x t) (i t) := cylD u (depthD r d v)
theorem blockD (r d : N M) (u : RV A x) (v : Num A i) :
    Num A fun t => block r d (x t) (i t) :=
  Num.tab (r:=fun t j => bit (x t) (plus (depth r d (i t)) j)) (Num.const d)
    (bitD u.up ((depthD r d v.up).add (Num.norm (V.last A))))

theorem block_read (r d : N M) (x : Real M) (n j : N M) (h : j < d) :
    look (block r d x n) j = bit x (plus (depth r d n) j) := by
  have t : Inside (fun j => bit x (plus (depth r d n) j)) :=
    graph_exists (bitD (RV.const x) ((Num.const _).add (Num.norm (V.root M))))
  exact look_tab t h

def obs (G : M.obj) (x : Real M) := view M (read M G x.v)
theorem obsV (G : M.obj) (u : RV A x) : RV A fun t => obs G (x t) :=
  RV.view ((V.const _).rd u.v)
theorem obs_eq (h : Borel G C) {x y : Real M} (u : Rel G x y) : obs G x = y := by
  have e : read M G x.v = y.v := by
    apply pick_spec (p:=M.atPair G x.v) u
    intro a t
    obtain ⟨v,w,q,s⟩ := (h.1 _).mp t
    obtain ⟨b,l⟩ := op_inj (M:=M) q
    rw [Real.ext b] at u
    exact l.trans (h.2.2 _ _ _ ((read_rel h.1).mpr s) u)
  rw [obs,e,view_eq]
theorem obs_rel (h : Borel G C) (x : Real M) : Rel G x (obs G x) := by
  obtain ⟨y,e⟩ := h.2.1 x
  rwa [obs_eq h e]

def mark (x : Real M) (i : N M) := M.ordered x.v i.v
def OnCore (B : M.obj) (x : Real M) (i : N M) := M.mem (mark x i) B
def query (y : Real M) (i n w : N M) := mark y (cp i (cp n w))
def Forecast (P : M.obj) (y : Real M) (i n w v : N M) :=
  M.mem (M.ordered (query y i n w) v.v) P

/-- A possibly partial, single-valued graph. No access to the future
bits or the unmarked input tape is included in the key. -/
def Predictor (P : M.obj) (m r d : N M) :=
  (∀ p, M.mem p P → ∃ y i n w v, p = M.ordered (query (M:=M) y i n w) (N.v v) ∧
    i < m ∧ Level (depth r d n) w ∧ Level d v) ∧
  ∀ y i n w v v', Forecast P y i n w v → Forecast P y i n w v' → v = v'

theorem forecastD (P : M.obj) (u : RV A y) (a : Num A i) (b : Num A j)
    (c : Num A k) (v : Num A l) :
    D A fun t => Forecast P (y t) (i t) (j t) (k t) (l t) :=
  ((u.v.ord (a.cp (b.cp c)).v).ord v.v).mem (V.const _)

def Correct (P : M.obj) (r d : N M) (x y : Real M) (i n : N M) :=
  Forecast P y i n (priorWord r d x n) (block r d x n)
def Tail (P : M.obj) (r d : N M) (x y : Real M) (i k : N M) :=
  ∀ n, k ≤ n → Correct P r d x y i n
def Eventually (P : M.obj) (r d : N M) (x y : Real M) (i : N M) :=
  ∃ k, Tail P r d x y i k

theorem correctD (P : M.obj) (r d : N M) (u : RV A x) (v : RV A y)
    (a : Num A i) (b : Num A j) : D A fun t => Correct P r d (x t) (y t) (i t) (j t) :=
  forecastD P v a b (prefixD r d u b) (blockD r d u b)
theorem tailD (P : M.obj) (r d : N M) (u : RV A x) (v : RV A y)
    (a : Num A i) (b : Num A j) : D A fun t => Tail P r d (x t) (y t) (i t) (j t) := by
  apply D.allN
  let n := Num.norm (V.last A)
  exact (b.up.le n).imp (correctD P r d u.up v.up a.up n)
theorem eventuallyD (P : M.obj) (r d : N M) (u : RV A x) (v : RV A y)
    (a : Num A i) : D A fun t => Eventually P r d (x t) (y t) (i t) := by
  apply D.exN
  exact tailD _ _ _ u.up v.up a.up (Num.norm (V.last A))
end IURevealed
