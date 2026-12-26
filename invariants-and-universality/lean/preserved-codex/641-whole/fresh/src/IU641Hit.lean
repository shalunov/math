import IU641Triangular
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open InvariantsUniversality.Chapter6
namespace Bands
variable {k n b i j l w z : N M}
variable {R B F x y : M.obj}


theorem slot_near (t : N M) (a : i ≤ b) (g : j ≤ b) :
    cp (slot k t i) j < startAt b := by
  apply ltS.mpr
  apply InternalJ.cp_mono _ g
  have even {r : N M} (h : r ≤ b) : ev r ≤ ev b :=
    ll (monoL _ h) (monoR _ h)
  unfold slot
  split
  next => exact ll (even a) (le_of_lt (next _))
  next u =>
    obtain ⟨d,rfl⟩ := decom ((split_lt i k).resolve_left (fun v => u (.inr v)))
    rw [cut_add]
    exact monoS (even (ll (leQ _ _) a))

theorem Reader.onSlot (r : Reader M R B F) (hx : M.mem x (grid M))
    {t : N M} (s : side x z = t)
    (a : startAt (val M B z) ≤ cp (slot (lo z) t i) j)
    (g : cp (slot (lo z) t i) j < lo (block R z (val M B z)))
    (u : i ≤ plus (lo z) (slot (lo z) t i)) :
    digit M (read M F x) i j ↔ look (block R z (val M B z)) (cp (slot (lo z) t i) j) ≠ 0 := by
  have out : val M B z < i ∨ val M B z < j := by
    rcases split_lt (val M B z) i with v|v
    · exact .inl v
    exact .inr ((split_lt _ _).resolve_right (fun w => nlt a (slot_near _ v w)))
  have near : i ≤ plus (lo z) (lo (block R z (val M B z))) :=
    ll u (monoR _ (le_of_lt (llt (cpL _ _) g)))
  have c : Ring B z i j := by
    unfold Ring
    rw [r.advance,step]
    exact ⟨out.imp le_of_lt le_of_lt,ltS.mpr (ll near (leQ _ _)),
      ltS.mpr (ll (le_of_lt (llt (cpR _ _) g)) (ll (leQ _ _) (leQ _ _)))⟩
  have no : ¬ (i = lo z ∧ j = val M B z) := by
    rintro ⟨rfl,rfl⟩
    exact out.elim (nlt (ll (row_le _) (r.large _))) (ir _)
  rw [r.bit _ hx _ _ _ c,pattern,ite_eq_right no,s]

theorem Reader.openTest (r : Reader M R B F) (hx : M.mem x (grid M))
    (hy : M.mem y (grid M)) (d : ∀ k, DenseCode M (arr M R k)) (s : Splits M x y k)
    (t : N M) : M.mem (M.ordered (read M F x)
      (splice M (read M F x) (read M F y) k)) (chartOpen M R k t) := by
  obtain ⟨z,rfl,rfl,l,v⟩ := chooseSide s t
  obtain ⟨a,ha,u,p⟩ := combine (r.graph.2 _ hx) (r.graph.2 _ hy) (lo z)
  apply (chart_spec _ _ _ _ _).mpr
  refine ⟨a,⟨ha,band_hits (d (lo z)) ha _ (startAt (val M B z)) ?_⟩,?_⟩
  · intro q hq bq
    obtain ⟨c,j,rfl⟩ := cp_onto q
    obtain ⟨i,rfl|rfl⟩ := parity c
    · have e : slot (lo z) 0 i = ev i := by rw [slot,ite_eq_left (.inl rfl)]
      rw [← e] at hq bq ⊢
      rw [← arm_bit,← u]
      apply r.onSlot hx l hq bq
      rw [e]
      exact ll (leP _ _) (leQ _ _)
    · have w : ¬ plus (lo z) i < lo z := nlt (leP _ _)
      have e : slot (lo z) 1 (plus (lo z) i) = S (ev i) := by
        rw [slot,ite_eq_right (fun g => g.elim nz w),cut_add]
      rw [← e] at hq bq ⊢
      rw [← arm_bit,← p,digit,seq_read (splice_seq _ _ _ _),ite_eq_right w]
      apply r.onSlot hy v hq bq
      rw [e]
      exact monoR _ (ll (leP _ _) (le_of_lt (next _)))
  · exact (congrArg (fun b => M.ordered (read M F x) b) p).trans
      (congrArg (fun b => M.ordered b (arm M (lo z) 1 a)) u)

theorem marked_thinning (M : Model.{u}) (R : M.obj) (d : ∀ k, DenseCode M (arr M R k)) :
    ∃ F, Triangle M (tests M R) F ∧ ContinuousOnGrid M F := by
  obtain ⟨B,F,r⟩ := build M R
  refine ⟨F,⟨r.graph,?_⟩,r.continuous⟩
  intro x y hx hy
  refine ⟨⟨fun h i => r.reflect hx hy i (h i),
    fun h i => r.triangular hx hy i (fun j _ => h j)⟩,r.triangular hx hy,?_⟩
  intro k s t
  rw [tests_at]
  exact r.openTest hx hy d s t

end Bands

theorem internal_marked_reader (M : Model.{u}) : MarkedReader M := by
  intro R _ d
  obtain ⟨F,h,_⟩ := Bands.marked_thinning M R d
  exact ⟨F,h⟩

/-- All X₃ assertions under the printed hypothesis alone. The witness
has domain the actual unordered three-subsets, fixed before B. -/
theorem x3_CM203 (ad : AD M) :
    (∃ F, FixedJ M (X3 M) F) ∧ Unary M (X3 M) ∧ Binary M (X3 M) ∧ Threshold3 M (X3 M) := by
  obtain ⟨J,h⟩ := fixedQ ad
  exact x3_threshold ad (internal_marked_reader M) h

end IU641.FO
