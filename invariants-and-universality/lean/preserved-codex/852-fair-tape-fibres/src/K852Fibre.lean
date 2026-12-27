import J821Masks
import IU851Sets
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}

/-- Full function space, as exact graphs on the internal ordinal. -/
def Assignment (M : Model.{u}) (g : M.obj) :=
  IU851.GraphOn M (IU851.C M) g ∧ ∀ t, M.mem t (IU851.C M) →
    Graph (val M (read M g t)) (read M g t)

def EventuallyLE (a b : Fn M) := ∃ k, ∀ n, k ≤ n → a n ≤ b n

theorem eventual_trans {a b c : Fn M} (u : EventuallyLE a b) (v : EventuallyLE b c) :
    EventuallyLE a c := by
  obtain ⟨j,d⟩ := u
  obtain ⟨k,e⟩ := v
  exact ⟨plus j k,fun n l => ll (d n (ll (leP _ _) l)) (e n (ll (leQ _ _) l))⟩

def Dominates (M : Model.{u}) (q g y : M.obj) (h : Fn M) :=
  ∀ t, M.mem t (IU851.C M) → read M q t = y → EventuallyLE (val M (read M g t)) h

theorem dominatesD {v : Γ → M.obj} {h : Γ → Fn M} (q g : M.obj) (a : V A v) (b : FnV A h) :
    D A (fun x => Dominates M q g (v x) (h x)) := by
  apply D.all
  let t := V.last A
  apply D.imp (t.mem (V.const _))
  apply D.imp (((V.const _).rd t).eq a.up)
  apply D.exN
  apply D.allN
  let n := Num.norm (V.last A.up.up)
  exact ((Num.norm (V.last A.up)).up.le n).imp
    ((Num.val ((V.const _).rd t.up.up) n).le (b.up.up.up.call n))

def FinBound (M : Model.{u}) (F g f : M.obj) (n m k : N M) :=
  ∀ t, M.mem t F → asN M (read M f t) < m → val M (read M g t) n ≤ k

theorem finD {l : Γ → N M} (F g f : M.obj) (u : Num A i) (v : Num A j) (w : Num A l) :
    D A (fun x => FinBound M F g f (i x) (j x) (l x)) := by
  unfold FinBound; fd

theorem finite_max (F g f : M.obj) (n m : N M)
    (inj : ∀ t z, M.mem t F → M.mem z F →
      asN M (read M f t) = asN M (read M f z) → t = z) :
    ∃ k, FinBound M F g f n m k := by
  apply D.ind (r:=fun a => ∃ k, FinBound M F g f n a k) _ _ _ m
  · apply D.exN
    exact finD _ _ _ (Num.const _) (Num.norm (V.root M)).up (Num.norm (V.last _))
  · exact ⟨0,fun _ _ h => (lt0 _ h).elim⟩
  · rintro a ⟨k,h⟩
    by_cases b : ∃ z, M.mem z F ∧ asN M (read M f z) = a
    · obtain ⟨z,hz,e⟩ := b
      refine ⟨plus k (val M (read M g z) n),fun t ht l => ?_⟩
      rcases ltS.mp l with d|d
      · rw [inj _ _ ht hz (d.trans e.symm)]
        exact leQ _ _
      exact ll (h _ ht d) (leP _ _)
    exact ⟨k,fun t ht l => h t ht ((ltS.mp l).resolve_left (fun e => b ⟨t,ht,e⟩))⟩

/-- The injection is chosen once per fibre. No family of enumerations is used. -/
theorem diagonal {Y q y : M.obj} (g : M.obj) (small : IU851.CountableFibres M Y q)
    (hy : M.mem y Y) : ∃ h : Fn M, Inside h ∧ Dominates M q g y h := by
  let F := IU851.fibre M q y
  obtain ⟨f,t,e⟩ := small y hy
  have fi (z) (a : M.mem z F) : (asN M (read M f z)).v = read M f z :=
    congrArg N.v (asN_v (⟨_,t.2 z a⟩ : N M))
  have inj (z w) (hz : M.mem z F) (hw : M.mem w F)
      (p : asN M (read M f z) = asN M (read M f w)) : z = w :=
    e _ _ hz hw ((fi z hz).symm.trans ((congrArg N.v p).trans (fi w hw)))
  let P := fun n => FinBound M F g f n (S n)
  let h := fun n => minim (P n)
  have d : Inside h := by
    apply graph_exists
    apply minD (P:=fun a => P (asN M a))
    let n := (Num.norm (V.root M)).up
    exact finD _ _ _ n n.s (Num.norm (V.last _))
  refine ⟨h,d,fun z hz r => ⟨asN M (read M f z),fun n l => ?_⟩⟩
  have v : LocalPred M (P n) := fun k => finD _ _ _ (Num.const _) (Num.const _) k
  exact (min_spec v (finite_max _ _ _ _ _ inj)).1 z
    ((IU851.mem_fibre _ _ _).mpr ⟨hz,r⟩) (ltS.mpr l)

def decode (b : Real M) (n : N M) := pick (0 : N M) (Mark b n)
theorem decodeD (h : RV A x) : FnV A (fun a => decode (x a)) := by
  unfold FnV decode
  apply Num.pick
  exact markD h.up.up (Num.norm (V.last A)).up (Num.norm (V.last _))
theorem decode_in (b : Real M) : Inside (decode b) :=
  (decodeD (A:=base M) (RV.const b)).internal M.empty

theorem encode {h : Fn M} (d : Inside h) : ∃ b : Real M, decode b = h := by
  let n := Num.norm (V.root M)
  obtain ⟨b,e⟩ := mark_set (fun i j => j = h i) (n.hi.eq ((FnV.fixed d).call n.lo))
  exact ⟨b,funext fun i => pick_spec ((e _ _).mpr rfl) (fun j => (e i j).mp)⟩

end IU852FO
