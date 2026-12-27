import IU8101Uniform

/-! One fixed tuple, one simultaneous family for all [n,m), read against
the actual restricted quotient. The least successful slot is defined
also for nonstandard block indices. -/
open IU16410 IU823FO IU8111
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200

def window (n m : N M) := Chart.part M M.omega
  (fun j => n ≤ asN M j ∧ asN M j < m)

theorem windowV {n m : Γ → N M} (h : Num A n) (k : Num A m) :
    V A (fun t => window (n t) (m t)) := by
  unfold window Chart.part
  apply V.pick (V.const _)
  fd

theorem window_spec (n m : N M) (j : M.obj) :
    M.mem j (window n m) ↔ M.mem j M.omega ∧ n ≤ asN M j ∧ asN M j < m := by
  apply Chart.part_spec
  fd

theorem window_mem (n m j : N M) :
    M.mem j.v (window n m) ↔ n ≤ j ∧ j < m := by
  rw [window_spec,asN_v,and_iff_right j.ok]

theorem window_sub (n m : N M) : M.sub (window n m) (initial M m.v) := by
  intro j hj
  let i : N M := ⟨j,((window_spec _ _ _).mp hj).1⟩
  exact (lt_prefix m i).mpr (((window_mem n m i).mp hj).2)

theorem window_zero (m : N M) : window 0 m = initial M m.v := by
  apply M.ext
  intro j
  refine ⟨window_sub 0 m j,fun h => ?_⟩
  let i : N M := ⟨j,prefix_sub m j h⟩
  exact (window_mem _ _ i).mpr ⟨zle _,(lt_prefix m i).mp h⟩

theorem window_empty (m : N M) : window m m = M.empty := by
  apply M.ext
  intro j
  exact iff_of_false (fun h => by
    obtain ⟨_,a,b⟩ := (window_spec _ _ _).mp h
    exact nlt a b) (M.empty_spec _)

variable {X Dm C R E I F U t x : M.obj}

theorem all_windows (ad : AD M) (h : CBER M X Dm C R E) :
    ∃ K T, On M M.omega T ∧ ∀ n m : N M, Names M X Dm C E (window n m)
      (IU821FO.entry M K (cp n m)) (read M T (cp n m).v) := by
  let j := Num.norm (V.root M)
  obtain ⟨L,l⟩ := IU641.FO.seq_exists (x:=fun i : N M => window (lo i) (hi i))
    (windowV j.lo j.hi)
  have b (i : N M) : ∃ n : N M, M.sub (read M L i.v) (initial M n.v) := by
    rw [IU641.FO.seq_read l]
    exact ⟨_,window_sub _ _⟩
  obtain ⟨K,T,s,w⟩ := uniform_enumerations ad h L b
  refine ⟨K,T,s,fun n m => ?_⟩
  have v := w (cp n m)
  rwa [IU641.FO.seq_read l,lo_cp,hi_cp] at v

def firstSlot (M : Model.{u}) (F x U : M.obj) :=
  pick 0 (Machine.Smallest (fun i : N M => M.mem (read M (read M F i.v) x) U))

theorem firstSlotN {F x U : Γ → M.obj} (v : V A F) (a : V A x) (b : V A U) :
    Num A (fun t => firstSlot M (F t) (x t) (U t)) := by
  unfold firstSlot Machine.Smallest
  apply Num.pick
  fd

theorem firstSlot_spec (e : Enumerates M X Dm E I F) (hx : M.mem x (Part M X I))
    (t : Sat M X E I U x) :
    let i := firstSlot M F x U
    let y := read M (read M F i.v) x
    M.mem y (Part M X I) ∧ q M X E I x = q M X E I y ∧ M.mem y U ∧
      ∀ j : N M, j < i → ¬ M.mem (read M (read M F j.v) x) U := by
  obtain ⟨i,s,k⟩ := least_entry e hx t
  have a : firstSlot M F x U = i := pick_spec
    (p:=Machine.Smallest (fun j : N M => M.mem (read M (read M F j.v) x) U)) s
    (fun _ b => Machine.Smallest.eq b s)
  dsimp only
  rw [a]
  exact ⟨k.1,k.2,s⟩

/-- A concrete continuation step whenever a set of eligible blocks
meets the specified next classes. No regularity of that set is needed
for the pointwise choice. -/
theorem fixed_block (hx : M.mem x (Part M X M.omega)) (ex : q M X E M.omega x = t)
    (a : M.sub I M.omega) (e : Enumerates M X Dm E I F)
    (hit : ∃ y, M.mem y (Part M X I) ∧ q M X E I y = rest M I t ∧ M.mem y U) :
    let z := rest M I x
    let i := firstSlot M F z U
    let y := read M (read M F i.v) z
    M.mem y (Part M X I) ∧ q M X E I y = rest M I t ∧ M.mem y U ∧
      (∀ j : N M, j < i → ¬ M.mem (read M (read M F j.v) z) U) ∧
      M.mem (patch M I x y) (Part M X M.omega) ∧ q M X E M.omega (patch M I x y) = t ∧
      rest M I (patch M I x y) = y := by
  obtain ⟨y,hy,qy,b⟩ := hit
  have r := (q_rest a X E x).trans (congrArg (rest M I) ex)
  obtain ⟨v,w,k,l⟩ := firstSlot_spec (U:=U) e (rest_mem a hx) ⟨y,hy,r.trans qy.symm,b⟩
  have eq := w.symm.trans r
  exact ⟨v,eq,k,l,patch_fixed a hx ex v eq⟩

theorem fixed_tuple_windows (ad : AD M) (h : CBER M X Dm C R E)
    (ht : M.mem t (Q M X E M.omega)) :
    ∃ x K T, M.mem x (Part M X M.omega) ∧ q M X E M.omega x = t ∧ On M M.omega T ∧
      ∀ n m : N M, let I := window n m
        let F := read M T (cp n m).v
        Names M X Dm C E I (IU821FO.entry M K (cp n m)) F ∧
          ∀ U, (∃ y, M.mem y (Part M X I) ∧ q M X E I y = rest M I t ∧ M.mem y U) →
            let z := rest M I x
            let i := firstSlot M F z U
            let y := read M (read M F i.v) z
            M.mem y (Part M X I) ∧ q M X E I y = rest M I t ∧ M.mem y U ∧
              (∀ j : N M, j < i → ¬ M.mem (read M (read M F j.v) z) U) ∧
              M.mem (patch M I x y) (Part M X M.omega) ∧ q M X E M.omega (patch M I x y) = t ∧
              rest M I (patch M I x y) = y := by
  obtain ⟨x,_,hx,ex,_⟩ := fixed_tuple_array ad h.family h.codes.presented t ht
  obtain ⟨K,T,k,w⟩ := all_windows ad h
  refine ⟨x,K,T,hx,ex,k,fun n m => ⟨w n m,fun U b => ?_⟩⟩
  exact fixed_block hx ex (fun j u => ((window_spec _ _ _).mp u).1) (w n m).2.1 b

end IU8101.FO
