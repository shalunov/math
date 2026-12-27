import IUTwist

/-! Corner three-cycles of cells in one fundamental region, by row and column shears. -/
noncomputable section
open Function Filter Topology Equiv
namespace ToralAbC.Grid

variable (G : Grid)
abbrev Box := Fin G.k.val × Fin G.s.val

def pt (i j : ℤ) (u v : ℝ) : V := (((i:ℝ) + u) / G.width, ((j:ℝ)+v)/G.s.val)
def point (p : G.Box) (u v : ℝ) := G.pt p.1.val p.2.val u v
def inner (t : ℝ) := G.ε ≤ t ∧ t ≤ 1-G.ε

theorem pt_in (i j : ℤ) {u v : ℝ} (hu : G.inner u) (hv : G.inner v) :
    G.cell i j (G.pt i j u v) := by
  have hs : (0:ℝ) < G.s.val := Nat.cast_pos.mpr G.s.property
  unfold inner at hu hv
  unfold cell pt Core
  dsimp
  rw [mul_div_cancel₀ _ G.width_pos.ne',mul_div_cancel₀ _ hs.ne']
  constructor <;> constructor <;> linarith

theorem row_step (b : ℤ → ℤ) (hb : Periodic b (G.s.val:ℤ)) (i j : ℤ)
    {u v : ℝ} (hv : G.inner v) :
    (G.rowProfile b hb G.width).horizontal.up (G.pt i j u v) = G.pt (i+b j) j u v := by
  have hs : (0:ℝ) < G.s.val := Nat.cast_pos.mpr G.s.property
  have h : Core G.ε j ((G.s.val:ℝ) * ((j+v) / G.s.val)) := by
    rw [mul_div_cancel₀ _ hs.ne']
    unfold inner at hv; unfold Core; constructor <;> linarith
  refine Prod.ext ?_ rfl
  simp only [rowProfile,Profile.horizontal,Profile.h,pt]
  rw [stair_on G.pos _ h]
  simp only [Int.cast_add,← add_div]
  ring_nf

theorem col_step (b : ℤ → ℤ) (hb : Periodic b (G.k.val:ℤ)) (i j : ℤ)
    {u v : ℝ} (hu : G.inner u) :
    (G.colProfile b hb).vertical.up (G.pt i j u v) = G.pt i (j+b i) u v := by
  have h : Core G.ε i (G.width * ((i+u) / G.width)) := by
    rw [mul_div_cancel₀ _ G.width_pos.ne']
    unfold inner at hu; unfold Core; constructor <;> linarith
  refine Prod.ext rfl ?_
  simp only [colProfile,Profile.vertical,Profile.v,pt]
  rw [stair_on G.pos _ h]
  simp only [Int.cast_add,← add_div]
  ring_nf

theorem row_back (b : ℤ → ℤ) (hb : Periodic b (G.s.val:ℤ)) (i j : ℤ)
    {u v : ℝ} (hv : G.inner v) :
    (G.rowProfile b hb G.width).horizontal.rev (G.pt i j u v) = G.pt (i-b j) j u v := by
  apply (G.rowProfile b hb G.width).horizontal.left.injective
  rw [Lift.right,G.row_step b hb _ _ hv,sub_add_cancel]

theorem col_back (b : ℤ → ℤ) (hb : Periodic b (G.k.val:ℤ)) (i j : ℤ)
    {u v : ℝ} (hu : G.inner u) :
    (G.colProfile b hb).vertical.rev (G.pt i j u v) = G.pt i (j-b i) u v := by
  apply (G.colProfile b hb).vertical.left.injective
  rw [Lift.right,G.col_step b hb _ _ hu,sub_add_cancel]

def Runs (p : G.Box → G.Box) := ∃ h : Lift, Respects G.a h ∧
  ∀ z u v, G.inner u → G.inner v → h.torus (πT (G.point z u v)) = πT (G.point (p z) u v)

variable {G} {p q : G.Box → G.Box}

theorem Runs.comp (hp : G.Runs p) (hq : G.Runs q) : G.Runs (p ∘ q) := by
  obtain ⟨f,hf,F⟩ := hp
  obtain ⟨g,hg,H⟩ := hq
  refine ⟨f.comp g,hf.comp hg,?_⟩
  intro z u v hu hv
  change down (f.up ∘ g.up) _ = _
  rw [f.deck.down_comp g.deck,comp_apply]
  change f.torus (g.torus _) = _
  rw [H _ _ _ hu hv,F _ _ _ hu hv,comp_apply]

theorem Runs.undo (hp : G.Runs p) (h : ∀ z, p (q z) = z) : G.Runs q := by
  obtain ⟨f,hf,F⟩ := hp
  refine ⟨f.symm,hf.symm,?_⟩
  intro z u v hu hv
  apply f.torus.injective
  change f.torus (f.torus.symm _) = _
  rw [Homeomorph.apply_symm_apply,F _ _ _ hu hv,h z]

private theorem modfin {m : ℕ} (x i : Fin m) :
    (x.val:ℤ) % (m:ℤ) = i.val ↔ x = i := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem modminus {m : ℕ} (x i b : Fin m) :
    ((x.val:ℤ) - (b.val - (i.val:ℤ))) % (m:ℤ) = i.val ↔ x = b := by
  have hi := Int.emod_eq_of_lt (a := (i.val:ℤ)) (b := (m:ℤ)) (by omega) (by omega)
  have hb := Int.emod_eq_of_lt (a := (b.val:ℤ)) (b := (m:ℤ)) (by omega) (by omega)
  have t := @Int.emod_eq_emod_iff_emod_sub_eq_zero
    ((x.val:ℤ) - (b.val - (i.val:ℤ))) (m:ℤ) (i.val:ℤ)
  have w := @Int.emod_eq_emod_iff_emod_sub_eq_zero (x.val:ℤ) (m:ℤ) (b.val:ℤ)
  rw [hi,show (x.val:ℤ) - (b.val - (i.val:ℤ)) - i.val = x.val - (b.val:ℤ) by ring] at t
  rw [hb] at w
  exact t.trans (w.symm.trans (modfin x b))

def pulse {m : ℕ} (i : Fin m) (d x : ℤ) := if x % m = i.val then d else 0

theorem pulse_period {m : ℕ} (i : Fin m) (d : ℤ) : Periodic (pulse i d) (m:ℤ) :=
  fun x => by simp only [pulse,Int.add_emod_right]

variable (G)
theorem corner (i b : Fin G.k.val) (j c : Fin G.s.val) (hi : i ≠ b) (hj : j ≠ c) :
    G.Runs (swap (i,j) (i,c) ∘ swap (i,j) (b,j)) := by
  let B := pulse j ((b.val:ℤ) - i.val)
  let D := pulse i ((c.val:ℤ) - j.val)
  have hB : Periodic B (G.s.val:ℤ) := pulse_period _ _
  have hD : Periodic D (G.k.val:ℤ) := pulse_period _ _
  let H := (G.rowProfile B hB G.width).horizontal
  let V' := (G.colProfile D hD).vertical
  have hH : Respects G.a H := G.horizontal_comm _
  have hV : Respects G.a V' := G.vertical_comm D hD
  let f := H.comp (V'.comp (H.symm.comp V'.symm))
  refine ⟨f,hH.comp (hV.comp (hH.symm.comp hV.symm)),?_⟩
  rintro ⟨x,y⟩ u v hu hv
  change down f.up _ = _
  rw [f.deck.covers]
  congr 1
  change H.up (V'.up (H.rev (V'.rev (G.pt x.val y.val u v)))) = _
  unfold H V'
  rw [G.col_back _ _ _ _ hu,G.row_back _ _ _ _ hv,G.col_step _ _ _ _ hu,G.row_step _ _ _ _ hv]
  by_cases hxi : x = i
  · subst x
    by_cases hyj : y = j
    · subst y
      simp [swap_apply_def,B,D,pulse,modfin,modminus,hj,point,Ne.symm hi]
    · by_cases hyc : y = c
      · subst y
        simp [swap_apply_def,B,D,pulse,modfin,modminus,hi,point,Ne.symm hj]
      · simp [swap_apply_def,B,D,pulse,modfin,modminus,hi,point,hyj,hyc]
  · by_cases hyj : y = j
    · subst y
      by_cases hxb : x = b
      · subst x
        simp [B,D,pulse,modfin,point,Ne.symm hi,Ne.symm hj]
      · simp [swap_apply_def,B,D,pulse,modfin,modminus,hj,point,hxi,hxb]
    · simp [swap_apply_def,B,D,pulse,modfin,hxi,hyj,point]

theorem rev_corner (i b : Fin G.k.val) (j c : Fin G.s.val) (hi : i ≠ b) (hj : j ≠ c) :
    G.Runs (swap (i,j) (b,j) ∘ swap (i,j) (i,c)) :=
  (G.corner i b j c hi hj).undo (fun z => by simp)

theorem vert_pair (i b : Fin G.k.val) (j c d : Fin G.s.val)
    (hi : i ≠ b) (hc : j ≠ c) (hd : j ≠ d) :
    G.Runs (swap (i,j) (i,c) ∘ swap (i,j) (i,d)) := by
  convert (G.corner i b j c hi hc).comp (G.rev_corner i b j d hi hd) using 1
  funext z; simp

def zeroRow : Fin G.s.val := ⟨0,G.s.property⟩

def cycle (i : Fin G.k.val) (m : Fin G.s.val) (z : G.Box) : G.Box :=
  if z.1 = i then (i, if h : z.2.val < m.val then ⟨z.2.val+1,by omega⟩
    else if z.2 = m then G.zeroRow else z.2) else z

theorem cycle_succ (i : Fin G.k.val) (m t : Fin G.s.val) (h : t.val = m.val+1) :
    G.cycle i t = swap (i,G.zeroRow) (i,t) ∘ G.cycle i m := by
  funext ⟨x,y⟩
  by_cases e : x = i
  · subst x
    simp only [cycle,ite_true,comp_apply,swap_apply_def,Prod.mk.injEq,true_and,zeroRow]
    split_ifs <;> simp only [Prod.mk.injEq,true_and,Fin.ext_iff] at * <;> first | contradiction | omega
  · simp [cycle,e,swap_apply_def]

theorem cycle_first (i : Fin G.k.val) (m : Fin G.s.val) (hm : m.val = 1) :
    G.cycle i m = swap (i,G.zeroRow) (i,m) := by
  rw [G.cycle_succ i G.zeroRow m hm]
  have h : G.cycle i G.zeroRow = id := by
    funext ⟨x,y⟩
    by_cases e : x = i
    · subst x
      by_cases hy : y = G.zeroRow
      · subst y; simp [cycle,zeroRow]
      · simp only [cycle,ite_true,dite_eq_right (show ¬ y.val < G.zeroRow.val from Nat.not_lt_zero _),ite_eq_right hy,id_eq]
    · simp [cycle,e]
  rw [h,comp_id]

theorem pt_wrap (i : ℤ) (u v : ℝ) :
    πT (G.pt i G.s.val u v) = πT (G.pt i 0 u v) := by
  refine Prod.ext rfl ?_
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨1,?_⟩
  have hs := (Nat.cast_pos.mpr G.s.property : (0:ℝ) < G.s.val).ne'
  change (1:ℤ) • (1:ℝ) = (((G.s.val:ℤ):ℝ)+v) / G.s.val - (((0:ℤ):ℝ)+v) / G.s.val
  rw [one_smul,Int.cast_natCast,Int.cast_zero,zero_add]
  field_simp
  ring

theorem cycle_last (i : Fin G.k.val) (m : Fin G.s.val) (hm : m.val+1 = G.s.val) :
    G.Runs (G.cycle i m) := by
  let b := pulse i 1
  have hb : Periodic b (G.k.val:ℤ) := pulse_period _ _
  let f := (G.colProfile b hb).vertical
  refine ⟨f,G.vertical_comm b hb,?_⟩
  rintro ⟨x,y⟩ u v hu _
  change down f.up (πT (G.pt x.val y.val u v)) = _
  rw [f.deck.covers,G.col_step b hb _ _ hu]
  by_cases ex : x = i
  · subst x
    by_cases ey : y = m
    · subst y
      simp only [cycle,ite_true,lt_self_iff_false,dite_false,point,zeroRow,b,pulse,modfin,
        Nat.cast_zero,show (m.val:ℤ)+1 = G.s.val by omega]
      exact G.pt_wrap _ _ _
    · have hlt : y.val < m.val := by omega
      simp [b,pulse,modfin,cycle,hlt,point]
  · simp [b,pulse,modfin,ex,cycle,point]

theorem lower_cycle (i b : Fin G.k.val) (hi : i ≠ b) (m t w : Fin G.s.val)
    (ht : t.val = m.val+1) (hw : w.val = t.val+1)
    (h : G.Runs (G.cycle i w)) : G.Runs (G.cycle i m) := by
  have hz : G.zeroRow.val = 0 := rfl
  have et : G.zeroRow ≠ t := by omega
  have ew : G.zeroRow ≠ w := by omega
  convert (G.vert_pair i b G.zeroRow t w hi et ew).comp h using 1
  funext z
  rw [G.cycle_succ i t w hw,G.cycle_succ i m t ht]
  simp

theorem base_swap (i b : Fin G.k.val) (hi : i ≠ b) (he : Even G.s.val)
    (t : Fin G.s.val) (ht : t.val = 1) :
    G.Runs (swap (i,G.zeroRow) (i,t)) := by
  have aux (n : ℕ) (w : Fin G.s.val) (hw : w.val = 2*n+1) (h : G.Runs (G.cycle i w)) :
      G.Runs (swap (i,G.zeroRow) (i,t)) := by
    induction n generalizing w with
    | zero =>
      have : w = t := by omega
      subst w
      rwa [G.cycle_first i t ht] at h
    | succ n ih =>
      let m : Fin G.s.val := ⟨2*n+1,by omega⟩
      let r : Fin G.s.val := ⟨2*n+2,by omega⟩
      exact ih m rfl (G.lower_cycle i b hi m r w rfl (by unfold r; omega) h)
  obtain ⟨j,hj⟩ := he
  let m : Fin G.s.val := ⟨G.s.val-1,by omega⟩
  exact aux (j-1) m (by simp only [m]; omega) (G.cycle_last i m (by simp only [m]; omega))

theorem run_id : G.Runs id := by
  refine ⟨Lift.one,fun _ => rfl,?_⟩
  intro z u v _ _
  change down id _ = _
  rw [down_id]; rfl

theorem run_eq (z : G.Box) : G.Runs (swap z z) := by
  convert G.run_id using 1
  funext w; simp

theorem chain (x y z : G.Box) (h : G.Runs (swap x y)) (h' : G.Runs (swap y z)) :
    G.Runs (swap x z) := by
  by_cases hxy : x = y
  · subst y; exact h'
  by_cases hxz : x = z
  · subst z; exact G.run_eq _
  rw [swap_comm x z,← Equiv.swap_mul_swap_mul_swap hxy hxz]
  exact (h'.comp h).comp h'

theorem vertical_origin (hk : 2 ≤ G.k.val) (he : Even G.s.val)
    (i : Fin G.k.val) (j : Fin G.s.val) :
    G.Runs (swap (i,G.zeroRow) (i,j)) := by
  have hs : 2 ≤ G.s.val := by have := G.s.property; obtain ⟨r,hr⟩ := he; omega
  let t : Fin G.s.val := ⟨1,by omega⟩
  have ht : G.zeroRow ≠ t := by simp [t,zeroRow]
  have hh : ∃ b : Fin G.k.val, i ≠ b := by
    by_cases e : i.val = 0
    · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff,e]⟩
    · exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff,e]⟩
  obtain ⟨b,hb⟩ := hh
  by_cases hj : G.zeroRow = j
  · subst j; exact G.run_eq _
  convert (G.vert_pair i b G.zeroRow j t hb hj ht).comp (G.base_swap i b hb he t rfl) using 1
  funext z; simp

theorem horizontal_origin (hk : 2 ≤ G.k.val) (he : Even G.s.val)
    (i b : Fin G.k.val) : G.Runs (swap (i,G.zeroRow) (b,G.zeroRow)) := by
  by_cases hi : i = b
  · subst b; exact G.run_eq _
  have hs : 2 ≤ G.s.val := by have := G.s.property; obtain ⟨r,hr⟩ := he; omega
  let t : Fin G.s.val := ⟨1,by omega⟩
  have ht : G.zeroRow ≠ t := by simp [t,zeroRow]
  convert (G.rev_corner i b G.zeroRow t hi ht).comp (G.vertical_origin hk he i t) using 1
  funext z; simp

theorem all_swaps (hk : 2 ≤ G.k.val) (he : Even G.s.val)
    (x y : G.Box) : G.Runs (swap x y) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨b,c⟩ := y
  have h := G.vertical_origin hk he i j
  rw [swap_comm] at h
  exact G.chain _ _ _ (G.chain _ _ _ h (G.horizontal_origin hk he i b))
    (G.vertical_origin hk he b c)

/-- Every untwisted box permutation is realizable on the closed inner rectangles for
the even row counts used by the twisting construction. -/
theorem all_permutations (hk : 2 ≤ G.k.val) (he : Even G.s.val)
    (σ : Equiv.Perm G.Box) : G.Runs σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact G.run_id
  | swap_mul σ x y _ h => exact (G.all_swaps hk he x y).comp h

end ToralAbC.Grid
