import IUS73Diagonal
/-! A fixed internally finite head suffices. Failure would give a mask
preserving every input degree but separating the output from itself. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

theorem small_boundary {W : Real M} {k n : N M} (h : NearStage W 0 k n) :
    Thin (fun t => OpenAt W 0 t ∧ ¬stage W 0 n t) k := by
  let F := Tail W 0 n
  have d : ChoiceDef M F := fun m v =>
    (stageD (RV.const W) (Num.const 0) m v).and ((stageR W 0 n) v).neg
  have empty (m) (l : m < n) (a) (p : F m a) : False :=
    p.2 (stage_mono (.inr l) _ p.1)
  have u (m) : Local m (F m) :=
    (total n m).elim (tailL W 0) (fun l a _ _ p => (empty m l a p).elim)
  apply pack_thin d u (fun l _ v => ⟨stage_mono l _ v.1,v.2⟩)
  · intro m
    rcases total n m with l|l
    · exact near_tail h l
    rw [blank _ (empty m l),zero_stretch]
    exact zle _
  rintro a ⟨e,v⟩
  obtain ⟨m,l⟩ := (covered _ _ _).mp e
  exact ⟨m,l,v⟩

theorem finite_head (ad : AD M) (h : ImageLaw I a H b) :
    ∃ n, Full I a H (high n) := by
  apply byContradiction
  intro bad
  obtain ⟨W,C,k,g,v⟩ := labels ad h
  obtain ⟨n,l⟩ := near_stage W 0 (S k)
  let z := tape (M:=M) (fun _ => 0)
  let seed := Cyl z n
  let Q := (diagonal W C (S k) seed).v
  have silent (i : N M) (u : i < n) : ¬ M.mem i.v Q := by
    have e := chain_zero W C (S k) seed
    have y : lo seed = n := lo_tab _ _
    have t := fixed_prefix W C (S k) seed 0 i (by rwa [e,y])
    rw [e,← unword_agree z n i u] at t
    have s : Inside (M:=M) (fun _ => 0) := graph_exists (Num.const _)
    unfold z at t
    rw [s.bit_tape] at t
    intro q
    exact nz ((bit_one.mpr q).symm.trans (by simpa using t))
  have cost : Thin (fun t => ∃ p, ¬away W C p Q t) (S k) :=
    thin_sum (F:=fun p t => ¬away W C p Q t) ad
      (fun p t => (awayD W C p (V.const Q) t).neg)
      (diagonal_cost W C (S k) seed ad v bad)
  apply (large_iff W k).mp g
  apply (evenSlots M).thin_image
  apply ((mix_pre Q (small_boundary l)).either cost).sub
  intro t ht
  change ¬OpenAt W 0 (arrayTape t) at ht
  have eq : Agree (pairMix Q t) (arrayTape t) n := by
    intro i u
    rw [pairMix,mix_bit,ite_eq_right (silent i u)]
  by_cases e : OpenAt W 0 (pairMix Q t)
  · exact .inl ⟨e,fun q => ht (stage_open _ (stageL _ _ _ _ _ eq q))⟩
  obtain ⟨p,u⟩ := (collision v ht e).mp (diagonal_equal W C (S k) seed I a H t)
  exact .inr ⟨p,fun q => u ((q.resolve_left ht).resolve_left e)⟩

theorem unused (ad : AD M) {Q : M.obj} (h : Full I a H Q) (i : N M)
    (v : ∀ j, M.mem (cp i j).v Q) : Fair M (Unchanged I a H i) := by
  have u := freeze ad h
  apply fair_mono (fair_both (((evenSlots M).fair_equiv _).mpr u) (resampled_fair i u))
  rintro t ⟨r,s⟩
  obtain ⟨z,p,q⟩ := fair_nonempty (fair_both r s)
  have e : mix Q (arrayTape t) z =
      mix Q (resample i (arrayTape t) (freshTape t)) z := by
    apply Real.by_bit;intro j
    rw [mix_bit,mix_bit,resample,Slots.insert_bit]
    split
    · rfl
    next l =>
      have f : ¬cp i (hi j) = j := fun w => l (w ▸ v (hi j))
      dsimp only [rowSlots]
      simp only [f,ite_false]
  change output I a H (arrayTape t) = output I a H (mix Q (arrayTape t) z) at p
  unfold Unchanged
  rw [p,e,q]

theorem bounded_essentials (ad : AD M) {n : N M} (h : Full I a H (high n))
    (i : N M) (t : M.mem i.v (essentials I a H)) : i < n := by
  apply (total n i).resolve_left
  intro q
  apply ((mem_essentials _ _ _ i).mp t).2
  exact unused ad h i fun j => (high_mem _ _).mpr (by rwa [lo_cp])

theorem finite_essentials (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b) :
    InternallyFinite (M:=M) (essentials I a H) := by
  obtain ⟨n,v⟩ := finite_head ad h
  let E := essentials I a H
  let P := fun i : N M => M.mem i.v E
  have reg : LocalPred M P := fun i => i.v.mem (V.const _)
  obtain ⟨f,u,t⟩ := counted reg ⟨n,bounded_essentials ad v⟩
  let g := fun x => (val M f (asN M x)).v
  have c : V (base M) g := (Num.val (V.const _) (Num.norm (V.root M))).v
  let m := count P
  have eq (i : N M) (l : i < m) : read M (graphOn M m.v g) i.v = (val M f i).v := by
    rw [rd_graph c l];unfold g; rw [asN_v]
  refine ⟨m,graphOn M m.v g,maps_graph c ?_,?_,?_⟩
  · intro x hx
    let i := (⟨x,nat_sub m x hx⟩ : N M)
    change P (val M f (asN M i.v))
    rw [asN_v];exact (t _).mpr ⟨i,hx,rfl⟩
  · intro i j l r q
    rw [eq i l,eq j r] at q
    exact u _ _ l r (N.ext q)
  intro x hx
  let i := (⟨x,essentials_nat d H x hx⟩ : N M)
  obtain ⟨j,w,e⟩ := (t i).mp hx
  exact ⟨j,w,(eq j w).trans (congrArg N.v e)⟩
end IU873Support
