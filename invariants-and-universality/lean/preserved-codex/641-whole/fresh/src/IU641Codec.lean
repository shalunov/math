import IU641Band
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


theorem decom (h : k ≤ i) : ∃ j, i = plus k j := by
  rcases split_sum k (S i) i (tll (next _) (leQ _ _)) with a|⟨j,_,e⟩
  · exact (nlt h a).elim
  exact ⟨j,e⟩

theorem cp_inv (a : N M) : cp (lo a) (hi a) = a := by
  obtain ⟨i,j,rfl⟩ := cp_onto a
  rw [lo_cp,hi_cp]

theorem grid_bits {x y : M.obj} (hx : M.mem x (grid M)) (hy : M.mem y (grid M))
    (e : ∀ i j, digit M x i j ↔ digit M y i j) : x = y := by
  apply grid_ext hx hy
  intro i
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,t⟩ := real_disagreement (((space_spec _ _ _).mp hx).2 _)
    (((space_spec _ _ _).mp hy).2 _) ne
  exact t (e i j)

/-- Realizing arbitrary definable arrays of bits as a single graph. -/
theorem generate {p : M.obj → N M → N M → Prop}
    (d : ∀ {Δ : Type u} {C : Ctx M Δ} {x : Δ → M.obj} {i j : Δ → N M},
      V C x → Num C i → Num C j → D C (fun a => p (x a) (i a) (j a))) :
    ∃ F, GraphOn M F (grid M) (grid M) ∧
      ∀ x, M.mem x (grid M) → ∀ i j, digit M (read M F x) i j ↔ p x i j := by
  let bits (x : M.obj) := pick M.empty fun r => ∀ t, M.mem t r ↔
      M.mem t M.omega ∧ p x (lo (asN M t)) (hi (asN M t))
  have dv {Δ : Type u} {C : Ctx M Δ} {x : Δ → M.obj} (h : V C x) :
      V C (fun a => bits (x a)) := by
    unfold bits
    apply V.pick (V.const _)
    repeat' first | with_reducible apply d | fo2
    exact h.up.up
  have spec (x : M.obj) (t : M.obj) : M.mem t (bits x) ↔ M.mem t M.omega ∧
      p x (lo (asN M t)) (hi (asN M t)) := by
    apply pick_set
    apply sep
    apply d <;> fd
  let Y (x : M.obj) := pick M.empty (IsSeq (channel M (bits x)))
  have seq (x : M.obj) : IsSeq (channel M (bits x)) (Y x) := by
    apply pick_set
    exact seq_exists (channelV (V.const _) (by fo))
  have dy : V (base M) Y := by
    unfold Y
    apply V.pick (V.const _)
    unfold IsSeq
    repeat' first | with_reducible apply channelV | with_reducible apply dv | fo2
  have gy (x : M.obj) : M.mem (Y x) (grid M) := by
    apply (space_spec _ _ _).mpr
    refine ⟨fun z => (seq _ _).trans (by simp only [seq_read (seq x)]),?_⟩
    intro i; rw [seq_read (seq x)]
    exact (M.power_spec _ _).mpr fun _ h => ((channel_mem _ _ _ _).mp h).1
  obtain ⟨F,g,e⟩ := make_graph (X:=grid M) dy (fun x _ => gy x)
  refine ⟨F,g,?_⟩
  intro x hx i j
  rw [e x hx,digit,seq_read (seq x),channel_mem,and_iff_right j.ok,asN_v,
    spec,and_iff_right (cp i j).ok,asN_v,lo_cp,hi_cp]

/-- A genuine interleaving inverse. The second component uses the
remaining odd channels, with its shared prefix supplied by the first. -/
theorem combine {x y : M.obj} (hx : M.mem x (grid M)) (hy : M.mem y (grid M)) (k : N M) :
    ∃ a, M.mem a (cantor M) ∧ x = arm M k 0 a ∧ splice M x y k = arm M k 1 a := by
  let p (q : N M) :=
    (hi (div2 (lo q)) = 0 ∧ digit M x (lo (div2 (lo q))) (hi q)) ∨
    (hi (div2 (lo q)) ≠ 0 ∧ digit M y (plus k (lo (div2 (lo q)))) (hi q))
  obtain ⟨a,h⟩ := sep M.omega (p:=fun t => p (asN M t)) (by unfold p digit div2 toggle; fx)
  have ha : M.mem a (cantor M) := (M.power_spec _ _).mpr fun t ht => ((h t).mp ht).1
  have even (i j : N M) : M.mem (cp (ev i) j).v a ↔ digit M x i j := by
    simp only [h,and_iff_right (cp (ev i) j).ok,asN_v,p,lo_cp,hi_cp,div_even,
      true_and,ne_eq,not_true_eq_false,false_and,or_false]
  have odd (i j : N M) : M.mem (cp (S (ev i)) j).v a ↔ digit M y (plus k i) j := by
    simp only [h,and_iff_right (cp (S (ev i)) j).ok,asN_v,p,lo_cp,hi_cp,div_odd,
      ne_eq,nz,false_and,not_false_eq_true,true_and,false_or]
  refine ⟨a,ha,grid_bits hx (arm_grid _ _ _ _) ?_,
    grid_bits (splice_grid hx hy k) (arm_grid _ _ _ _) ?_⟩
  · intro i j
    rw [arm_bit,slot,ite_eq_left (.inl rfl),even]
  · intro i j
    rw [arm_bit,slot,digit,seq_read (splice_seq _ _ _ _)]
    rcases split_lt i k with v|v
    · rw [ite_eq_left v,ite_eq_left (.inr v),even]; rfl
    · rw [ite_eq_right (nlt v),ite_eq_right (fun w => w.elim nz (nlt v)),odd]
      obtain ⟨r,rfl⟩ := decom v
      rw [cut_add]; rfl

end Bands
end IU641.FO
