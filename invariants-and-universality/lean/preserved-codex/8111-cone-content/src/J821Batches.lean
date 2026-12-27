import J821Masks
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

theorem expD (a : Num A i) (b : Num A j) : Num A (fun t => exponent (i t) (j t)) :=
  a.add (b.s.add (b.s.add b.s))

theorem later_near {B : Real M} {j k m n : N M} (b : NearStage B j k m)
    (l : m ≤ n) : NearStage B j k n := by
  obtain ⟨i,r,h⟩ := b
  exact ⟨i,reaches_later r l,h⟩

theorem thresholds (B : Real M) (j k : N M) :
    ∃ u : Fn M, Inside u ∧ ∀ i, i ≤ u i ∧ u i ≤ u (S i) ∧ NearStage B j (exponent k (S i)) (u i) := by
  let t := fun i => minim (NearStage B j (exponent k (S i)))
  have a : Inside t := by
    apply graph_exists
    apply minD
    exact nearD (RV.const _) (Num.const _) (expD (Num.const _)
      (Num.norm (V.root M)).up.s) (Num.norm (V.last _))
  have r (i) : NearStage B j (exponent k (S i)) (t i) :=
    (min_spec (P:=NearStage B j (exponent k (S i))) (fun d => nearD (RV.const _)
      (Num.const _) (Num.const _) d) (near_stage _ _ _)).1
  let v := fun i m => S (plus (plus m (S i)) (t (S i)))
  have d : Step v := fun h b => ((b.add h.s).add ((FnV.fixed a).call h.s)).s
  let u := iter (t 0) v
  have g : Inside u := graph_exists (Num.iter (s:=fun _ => v) (Num.const _)
    (Num.norm (V.root M)) (d (Num.norm (V.last (base M))).up (Num.norm (V.last _))))
  have e (i) : u (S i) = S (plus (plus (u i) (S i)) (t (S i))) := iter_succ _ d i
  refine ⟨u,g,fun i => ⟨?_,?_,later_near (r i) ?_⟩⟩
  · rcases casesN i with rfl|⟨p,rfl⟩
    · exact zle _
    rw [e]; exact .inr (ltS.mpr (ll (leQ _ _) (leP _ _)))
  · rw [e]; exact .inr (ltS.mpr (ll (leP _ _) (leP _ _)))
  · rcases casesN i with rfl|⟨p,rfl⟩
    · exact .inl (iter_zero _ d).symm
    rw [e]; exact .inr (ltS.mpr (leQ _ _))

def batch (B : Real M) (j : N M) (u : Fn M) (i : N M) (a : Real M) :=
  stage B j (u i) a ∧ (i = 0 ∨ ¬stage B j (u (pred i)) a)
variable {u : Fn M} {B : Real M} {j k : N M}

theorem batchD (B : Real M) (j : N M) (a : Inside u) (d : Num A i) (b : RV A x) :
    D A (fun t => batch B j u (i t) (x t)) := by
  let g := FnV.fixed (A:=A) a
  exact (stageD (RV.const _) (Num.const _) (g.call d) b).and
    ((d.eq (Num.const _)).or (stageD (RV.const _) (Num.const _) (g.call d.pred) b).neg)

theorem batchR (B : Real M) (j i : N M) (a : Inside u) : Region M (batch B j u i) :=
  fun t => batchD _ _ a (Num.const _) t

theorem batch_masks (B : Real M) (j : N M) (a : Inside u) :
    ∃ q : Fn M, Inside q ∧ ∀ i, ExactMask (q i) (u i) (batch B j u i) := by
  let P := fun i t => ExactMask t (u i) (batch B j u i)
  have d : SeqDef M P := by
    intro Γ A i k l r
    apply D.allN
    let w := Num.norm (V.last A)
    apply D.iff (maskD r.up w)
    apply D.exR
    let y := RV.view (V.last A.up)
    exact (w.up.eq (cylD y ((FnV.fixed a).call l.up.up))).and (batchD B j a l.up.up y)
  refine ⟨fun i => minim (P i),graph_exists (minD (P:=fun v => P (asN M v))
    (d (Num.norm (V.root M)).up (Num.norm (V.last _)))),fun i =>
    (min_spec (P:=P i) (SeqDef.row d i) (exact_mask (batchR B j i a) _)).1⟩

theorem batches {B : Real M} {k : N M} (h : Bound B (exponent k 0)) :
    ∃ q, Inside q ∧ Safe k q ∧ ∀ x, OpenAt B (exponent k 0) x → ∃ i, Banned (q i) x := by
  let j := exponent k 0
  obtain ⟨u,a,b⟩ := thresholds B j k
  obtain ⟨q,t,e⟩ := batch_masks B j a
  have es (i) : batch B j u (S i) = Tail B j (u i) (u (S i)) := by
    funext x; simp [batch,Tail,pred_s,sn]
  have l (i) : Local (u i) (batch B j u i) := by
    rcases casesN i with rfl|⟨n,rfl⟩
    · unfold batch; simp only [true_or,and_true]
      exact stageL _ _ _
    rw [es]; exact tailL _ _ (b n).2.1
  refine ⟨q,t,fun i => (e i).legal (batchR _ _ i a) (l i) ?_,fun x hx => ?_⟩
  · rcases casesN i with rfl|⟨n,rfl⟩
    · unfold batch; simp only [true_or,and_true]
      exact (bound_iff _ _).mp h _
    rw [es]; exact near_tail (b n).2.2 (b n).2.1
  obtain ⟨m,r⟩ := (covered _ _ _).mp hx
  obtain ⟨i,p,f⟩ := Machine.least (P:=fun i => stage B j (u i) x)
    (stageD (RV.const _) (Num.const _) ((FnV.fixed a).call (Num.norm (V.root _))) (RV.const _))
    ⟨m,stage_mono (b m).1 x r⟩
  refine ⟨i,((e i).bans (l i) x).mpr ⟨p,?_⟩⟩
  rcases casesN i with rfl|⟨n,rfl⟩
  · exact .inl rfl
  exact .inr (by rw [pred_s]; exact f n (next n))

theorem projection_positive {s : Fn M} (hs : Inside s) (h : FiniteAvoidance s k)
    (U : Real M) (b : Bound U (exponent k 0)) :
    ∃ x, Projection s k x ∧ ¬OpenAt U (exponent k 0) x := by
  obtain ⟨q,a,e,d⟩ := batches b
  apply Classical.byContradiction
  intro v
  exact no_batched_cover hs h a e (fun x p => d x (not_not.mp (fun w => v ⟨x,p,w⟩)))
end IU821FO
