import J821Thin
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

/- A key h is (round, accumulated full history). The open envelope
at h covers all safe continuations of that exact history. -/
def Encloses (s : Fn M) (k h : N M) (B : Real M) :=
  ∀ z : M.obj, Safe k (val M z) → stateI s (val M z) (lo h) = hi h →
    OpenAt B 0 (fstReal (runI s (val M z)))
def response (s : Fn M) (h : N M) := moveI s (lo h) (hi h)
def branch (s : Fn M) (h b : N M) := cp (S (lo h)) (cp (hi h) (cp (response s h) b))
def Env (M : Model.{u}) (G : M.obj) (h : N M) := OpenAt (entry M G h) 0
def Fits (s : Fn M) (k : N M) (G : M.obj) (h : N M) (a : Real M) (c : N M) :=
  hi c ≤ c ∧ Legal (lo c) (exponent k (lo h)) ∧
    stage (entry M G (branch s h (lo c))) 0 (hi c) a
def Can (s : Fn M) (k : N M) (G : M.obj) (h : N M) (a : Real M) :=
  bit a (lo h) = bool (lo (response s h)) ∧ ∃ c, Fits s k G h a c

variable {s q : Fn M} {k h b : N M} {G : M.obj} {a : Real M}

theorem fv (p : V A f) : FnV A (fun t => val M (f t)) :=
  Num.val p.up (Num.norm (V.last _))
theorem enclosesD (hs : Inside s) (k : N M) : ChoiceDef M (Encloses s k) := by
  intro Γ A i x t d
  apply D.all
  let u := fv (V.last A)
  exact (safeD (Num.const _) u).imp (((codeI hs u t.up.lo).eq t.up.hi).imp
    (openD d.up (Num.const _) (fstD (runID hs u))))

theorem all_open (M : Model.{u}) : ∃ B : Real M, ∀ a, OpenAt B 0 a := by
  obtain ⟨B,r⟩ := mark_set (M:=M) (fun _ _ => (0:N M) = 0)
    ((Num.const _).eq (Num.const _))
  exact ⟨B,fun a => ⟨_,(r _ _).mpr rfl,own a 0⟩⟩
theorem optimize_env (ad : AD M) (hs : Inside s) (k b : N M) :
    ∃ G : M.obj, ∀ h, Optimal (Encloses s k h) (plus b (S h)) (entry M G h) := by
  obtain ⟨B,r⟩ := all_open M
  exact optimize (r:=fun i => plus b (S i)) ad (enclosesD hs k)
    (graph_exists ((Num.const _).add (Num.norm (V.root _)).s))
    (fun _ => ⟨B,fun _ _ _ => r _⟩)

theorem respD (hs : Inside s) (t : Num A i) :
    Num A (fun u => response s (i u)) := (FnV.fixed hs).call (t.lo.cp t.hi)
theorem branchD (hs : Inside s) (t : Num A i) (v : Num A j) :
    Num A (fun u => branch s (i u) (j u)) :=
  t.lo.s.cp (t.hi.cp ((respD hs t).cp v))
theorem envD (G : M.obj) (t : Num A i) (v : RV A x) :
    D A (fun u => Env M G (i u) (x u)) :=
  openD (entryD (V.const _) t) (Num.const _) v
theorem fitsD (hs : Inside s) (k : N M) (G : M.obj) (t : Num A i)
    (v : RV A x) (c : Num A j) : D A (fun u => Fits s k G (i u) (x u) (j u)) :=
  (c.hi.le c).and ((boundD (finiteOpenD c.lo) (expD (Num.const _) t.lo)).and
    (stageD (entryD (V.const _) (branchD hs t c.lo)) (Num.const _) c.hi v))
theorem canD (hs : Inside s) (k : N M) (G : M.obj) : ChoiceDef M (Can s k G) := by
  intro Γ A i x t v
  apply D.and ((bitD v t.lo).eq (respD hs t).lo.bool)
  apply D.exN
  exact fitsD hs k G t.up v.up (Num.norm (V.last _))

theorem fitsL (s : Fn M) (k : N M) (G : M.obj) (h c : N M) :
    Local c (fun x => Fits s k G h x c) :=
  fun _ _ e ⟨l,t,v⟩ => ⟨l,t,stageL _ _ _ _ _ (e.mono l) v⟩
theorem canO (s : Fn M) (k : N M) (G : M.obj) (h : N M) : Overt (Can s k G h) := by
  rintro a ⟨t,c,r⟩
  refine ⟨plus (S (lo h)) c,fun y e => ⟨?_,c,fitsL _ _ _ _ _ _ _ (e.mono (leQ _ _)) r⟩⟩
  exact (e _ (tll (next _) (leP _ _))).symm.trans t

theorem fst_value (p : Fn M) (hp : Inside p) (n : N M) :
    bit (fstReal p) n = bool (lo (p n)) :=
  Inside.bit_tape (a:=fun i => lo (p i))
    (graph_exists ((FnV.fixed hp).call (Num.norm (V.root M))).lo) n

theorem can_play (hs : Inside s) (g : ∀ h, Encloses s k h (entry M G h))
    (d : Inside q) (e : Safe k q) (l : stateI s q (lo h) = hi h) :
    Can s k G h (fstReal (runI s q)) := by
  obtain ⟨z,rfl⟩ := d.repr
  let b := val M z (lo h)
  have t : stateI s (val M z) (lo (branch s h b)) = hi (branch s h b) := by
    rw [branch,lo_cp,hi_cp,show stateI s (val M z) (S (lo h)) =
      stepI s (val M z) (lo h) (stateI s (val M z) (lo h)) from iter_succ _ (stI hs d) _,l]
    rfl
  obtain ⟨m,u⟩ := (covered _ _ _).mp (g _ z e t)
  refine ⟨?_,cp b m,?_⟩
  · rw [fst_value _ (runI_in hs d),runI,l]; rfl
  · rw [Fits,lo_cp,hi_cp]; exact ⟨cpR _ _,e _,u⟩

def Pass (s : Fn M) (k : N M) (G : M.obj) (a : Real M) :=
  ∀ h, Env M G h a → Can s k G h a

theorem defect (ad : AD M) (hs : Inside s)
    (g : ∀ h, Optimal (Encloses s k h) (plus b (S h)) (entry M G h)) :
    Thin (fun x => ¬ Pass s k G x) b := by
  let F := fun h a => Env M G h a ∧ ¬Can s k G h a
  have d : ChoiceDef M F := fun i x => (envD G i x).and (canD hs k G i x).neg
  apply Thin.sub (P:=fun x => ∃ h, F h x)
  · apply thin_sum ad d
    intro h
    obtain ⟨W,u,e⟩ := shrink (entry M G h) 0 0 (P:=Can s k G h)
      (fun v => canD hs k G (Num.const _) v) (canO _ _ _ _)
    have w : Encloses s k h W := fun z t l => (e _).mpr
      ⟨(g h).1 z t l,can_play hs (fun i => (g i).1) (fnVal _ _) t l⟩
    exact (approximate_thin (g h) w u).sub fun x ⟨p,q⟩ => ⟨p,fun r => q ((e x).mp r).2⟩
  intro x l
  apply Classical.byContradiction
  intro v
  exact l fun h r => not_not.mp (fun u => v ⟨h,r,u⟩)
end IU821FO
