import IU641Path
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open TailLift
namespace Trio
variable {F X Y : M.obj} {p q k l a b i j r d n : N M} {x y z : M.obj}
variable {W P : M.obj}


def limit (P : M.obj) (i : N M) :=
  pick M.empty (IsSeq fun r : N M => read M (branch P (S r) i) r.v)

theorem limitV (P : M.obj) {i : Γ → N M} (hi : Num A i) :
    V A (fun a => limit P (i a)) := by
  unfold limit
  apply V.pick (V.const _)
  unfold IsSeq
  repeat' first | with_reducible apply branchV | fo2

theorem limitSeq (P : M.obj) (i : N M) :
    IsSeq (fun r : N M => read M (branch P (S r) i) r.v) (limit P i) := by
  apply pick_set
  exact seq_exists ((branchV P (Num.norm (V.root M)).s (Num.const i)).rd (by fo))

theorem limit_grid (P : M.obj) (i : N M) : M.mem (limit P i) (grid M) := by
  have h := limitSeq P i
  apply (space_spec _ _ _).mpr
  refine ⟨fun z => (h _).trans (by simp only [seq_read h]),?_⟩
  intro r; rw [seq_read h]
  exact ((space_spec _ _ _).mp (branch_mem P (S r) i)).2 r

def Limits (F P X : M.obj) := ∀ i : N M, arr M X i = read M F (limit P i)

theorem limits (F P : M.obj) : ∃ X, Limits (M:=M) F P X := by
  obtain ⟨X,h⟩ := seq_exists (x:=fun i => read M F (limit P i))
    ((V.const F).rd (limitV P (Num.norm (V.root M))))
  exact ⟨X,seq_read h⟩

theorem Path.close (h : Path F W P) (red : Reduction1 M F) (t : Limits F P X) (n l d : N M) :
    ∃ m, n ≤ m ∧ Same X (sample F (val M P m)) l d := by
  let c (i b : N M) := ∀ y, M.mem y (grid M) → Square M (limit P i) y b →
    Square M (read M F (limit P i)) (read M F y) (plus l d)
  obtain ⟨a,u⟩ := boundN (p:=c) (by
    intro Δ C i b hi hb
    unfold c Square digit
    repeat' first | with_reducible apply limitV | fo2)
    (threeN M) (fun i _ => red.2.1 _ (limit_grid P i) _)
  refine ⟨plus n a,leP _ _,?_⟩
  intro i hi r hr j hj
  obtain ⟨b,e,g⟩ := u _ hi
  have q : Square M (limit P i) (branch P (plus n a) i) b := by
    intro k v hk _
    rw [digit,digit,seq_read (limitSeq _ _),h.fixed hi (tll hk (ll e (leQ _ _)))]
  rw [t,sample,out_eq]
  exact g _ (branch_mem _ _ _) q r j (tll hr (leP _ _)) (tll hj (leQ _ _))

theorem Path.exact_record (h : Path F W P) (red : Reduction1 M F) (t : Limits F P X)
    (hd : d < depth (val M P n)) :
    Record M X i r d ↔ Record M (sample F (val M P n)) i r d := by
  obtain ⟨m,l,u⟩ := h.close red t n (S r) (S d)
  exact Iff.trans ⟨u.carry (next _) (next _),u.symm.carry (next _) (next _)⟩ (h.records hd l)

/-- At every stage at least one new record, at an unbounded row,
and no record in its depth band with a different label. -/
theorem Path.word (h : Path F W P) (red : Reduction1 M F) (t : Limits F P X) :
    ∃ D, (∀ n, n ≤ val M D n ∧ val M D n < val M D (S n)) ∧
      (∀ n, ∃ r d, n ≤ r ∧ Band M D n d ∧ Record M X (val M W n) r d) ∧
      ∀ n i r d, Band M D n d → Record M X i r d → i = val M W n := by
  obtain ⟨D,g⟩ := graph_exists (t:=fun n => depth (val M P n)) (by unfold depth; fd)
  refine ⟨D,?_,?_,?_⟩
  · intro n; rw [g.fun_eq]; exact ⟨h.largeD _,(h n).2.2.1⟩
  · intro n
    obtain ⟨r,d,a,b,c,u⟩ := (h n).2.2.2.2.2.1
    refine ⟨r,d,ll (h.largeL _) a,?_,(h.exact_record red t c).mpr u⟩
    unfold Band
    rw [g.fun_eq]; exact ⟨b,c⟩
  · intro n i r d b a
    unfold Band at b
    rw [g.fun_eq] at b
    exact (h n).2.2.2.2.2.2 i r d b.1 b.2 ((h.exact_record red t b.2).mp a)

end Trio
end IU641.FO
