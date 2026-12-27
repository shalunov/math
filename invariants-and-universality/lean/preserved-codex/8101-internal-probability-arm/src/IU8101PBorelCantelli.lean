import IU8101PIndependentTrials
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ θ τ E Z U : M.obj}

def misses (M : Model.{u}) (X Z : M.obj) (n k : N M) :=
  ClopenDiff M (Part M X M.omega) (window M X Z M.omega n k)

theorem miss_event (p : Codes M X Dm C R) (z : Trials M X Dm E μ Z) (n k : N M) :
    Event (piChart M X Dm M.omega) (misses M X Z n k) :=
  diff_event (whole_event _ _ _) (window_event p z _ _ (fun i _ => i.ok))

theorem miss_grows (X Z : M.obj) (n : N M) {i j : N M} (h : i ≤ j) :
    M.sub (misses M X Z n i) (misses M X Z n j) := by
  intro x hx
  unfold misses at *
  rw [clopenDiff_spec] at hx ⊢
  exact ⟨hx.1,fun y => hx.2 (window_decreases _ _ _ h _ y)⟩

theorem miss_step (X Z : M.obj) (n i : N M) :
    M.sub (ClopenDiff M (misses M X Z n (S i)) (misses M X Z n i))
      (coordEvent M X i (ClopenDiff M (read M X i.v) (read M Z i.v))) := by
  intro x hx
  unfold misses at hx
  rw [clopenDiff_spec,clopenDiff_spec,clopenDiff_spec] at hx
  obtain ⟨⟨b,y⟩,t⟩ := hx
  rw [coord_spec,clopenDiff_spec]
  refine ⟨b,((mem_part _ _ _ _).mp b).2 _ i.ok,fun h => ?_⟩
  have d : M.mem x (window M X Z M.omega n i) := by by_contra r;exact t ⟨b,r⟩
  apply y
  refine (window_spec _ _ _ _ _ _).mpr ⟨b,fun j l g => ?_⟩
  rcases ltS.mp l with rfl|k
  · exact h
  exact ((window_spec _ _ _ _ _ _).mp d).2 _ k g

theorem miss_estimate (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm θ)
    (m : ProductLaw M X Dm θ M.omega τ) (z : Trials M X Dm E μ Z) (r : Rare M X θ Z)
    (n k : N M) : n ≤ k →
    M.sub (CutAdd M (RationalCut M (reserve k)) (read M τ (misses M X Z n k))) (RationalCut M (reserve n)) := by
  let P := fun i : N M => n ≤ i →
    M.sub (CutAdd M (RationalCut M (reserve i)) (read M τ (misses M X Z n i))) (RationalCut M (reserve n))
  have d : D (base M) (fun x => P (asN M x)) := by
    let i := Num.norm (V.root M)
    have y := vClopenDiff (V.const (Part M X M.omega)) (vWindow X Z M.omega (Num.const n) i)
    have w := vCutOp false (vReserve i) ((V.const τ).rd y)
    exact ((Num.const n).le i).imp (D.all (((V.last _).mem w.up).imp ((V.last _).mem (V.const _))))
  have b : P n := by
    intro _
    have e : misses M X Z n n = M.empty := by
      apply M.ext
      intro x
      rw [misses,clopenDiff_spec,window_spec]
      exact iff_of_false (fun h => h.2 ⟨h.1,fun i y a => (ir _ (tll y a)).elim⟩) (M.empty_spec _)
    rw [e,m.1.empty,cut_add_zero (rationalCut_mem _)]
    exact fun _ h => h
  refine D.ind (r:=P) d ?_ ?_ k
  · intro y
    rcases y with e|l
    · exact e ▸ b (.inl rfl)
    exact (lt0 _ l).elim
  intro i ih l
  rcases l with e|l
  · exact e ▸ b (.inl rfl)
  have o : M.sub M.omega M.omega := fun _ g => g
  have v := miss_event p z n i
  have u := miss_event p z n (S i)
  have a := diff_event u v
  have f := diff_event (row_top _ _) (z.2 i).1
  have j := pi_mono p o m.1 a (coord_event p i f) (miss_step X Z n i)
  rw [coordinate_value ad p s m i f] at j
  have y := m.1.cuts _ a
  have h := m.1.cuts _ v
  have w := cut_add_mono (rationalCut_mem (reserve (S i))) y (rationalCut_mem (reserve (S i)))
    (rationalCut_mem (errorQ i)) (fun _ t => t) (fun _ t => r i _ (j _ t))
  have q := cut_add_mono (cutAdd_mem (rationalCut_mem _) y) h
    (cutAdd_mem (rationalCut_mem _) (rationalCut_mem _)) h w (fun _ x => x)
  rw [reserve_eq,cut_add_assoc (rationalCut_mem _) y h,←pi_diff p o m.1 u v
    (miss_grows _ _ _ (.inr (next i)))] at q
  exact fun _ t => ih (ltS.mp l) _ (q _ t)

theorem tail_estimate (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm θ)
    (m : ProductLaw M X Dm θ M.omega τ) (z : Trials M X Dm E μ Z) (r : Rare M X θ Z)
    (n : N M) :
    M.sub (read M τ (ClopenDiff M (Part M X M.omega) (onward M X Z n))) (RationalCut M (reserve n)) := by
  let G := tab M M.omega fun i => misses M X Z n (asN M i)
  have g (i : N M) : read M G i.v = misses M X Z n i := by
    unfold G misses
    rw [(tab_spec _ (vClopenDiff (V.const (Part M X M.omega))
      (vWindow X Z M.omega (Num.const n) (Num.norm (V.root M))))).2 _ i.ok,asN_v]
  have d (i : N M) : Event (piChart M X Dm M.omega) (read M G i.v) := by rw [g];exact miss_event p z _ _
  have e := diff_event (whole_event _ _ _) (onward_event p z n)
  have l : UpLimit M G (ClopenDiff M (Part M X M.omega) (onward M X Z n)) := by
    refine ⟨fun i j h => by rw [g,g];exact miss_grows _ _ _ h,fun x => ?_⟩
    simp only [g,misses,clopenDiff_spec,window_limit]
    refine ⟨fun ⟨a,b⟩ => ?_,fun ⟨i,h,y⟩ => ⟨h,fun w => y (w i)⟩⟩
    obtain ⟨i,t⟩ := not_forall.mp b
    exact ⟨i,a,t⟩
  intro x hx
  obtain ⟨k,h⟩ := ((pi_limits ad p s (fun _ b => b) m d e).1 l x).mp hx
  rw [g] at h
  let i := plus n k
  have y := pi_mono p (fun _ b => b) m.1 (miss_event p z n k) (miss_event p z n i)
    (miss_grows _ _ _ (leQ _ _)) x h
  apply miss_estimate ad p s m z r n i (leP _ _) x
  have a := m.1.cuts _ (miss_event p z n i)
  rw [cutAdd_comm (rationalCut_mem _) a]
  exact cut_add_increasing a (rationalCut_mem _) _ y

theorem borel_cantelli (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm θ)
    (m : ProductLaw M X Dm θ M.omega τ) (z : Trials M X Dm E μ Z) (r : Rare M X θ Z)
    (u : Event (piChart M X Dm M.omega) U) (e : ∀ n : N M, M.sub (onward M X Z n) U) :
    read M τ U = CutOne M := by
  have o : M.sub M.omega M.omega := fun _ g => g
  apply (pi_full_iff p o m.1 u).mpr
  apply M.ext
  intro x
  refine ⟨fun h => (reserve_vanish x (fun n => tail_estimate ad p s m z r n x ?_)).elim,
    fun y => (M.empty_spec _ y).elim⟩
  apply pi_mono p o m.1 (diff_event (whole_event _ _ _) u) (diff_event (whole_event _ _ _) (onward_event p z n)) _ x h
  intro y hy
  rw [clopenDiff_spec] at hy ⊢
  exact ⟨hy.1,fun t => hy.2 (e n _ t)⟩

end IU8101.FO.Probability
