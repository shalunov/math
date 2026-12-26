import IU882Commute
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-- Self-commutation rules out a free ultrafilter concentrating on an
internally enumerated set. The induction is in the model's own omega. -/
theorem avoids_enum {X U} (u : Ultra M X U) (c : Commutes M U)
    (free : ∀ p, Big M U (fun x => x ≠ p))
    (P : N M → M.obj → Prop)
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {f : Γ → M.obj},
      Num A i → V A f → D A (fun t => P (i t) (f t)))
    (unique : ∀ i x y, P i x → P i y → x = y) :
    Big M U (fun x => ¬ ∃ i, P i x) := by
  have init (n : N M) : Big M U fun x => ∀ i, i < n → ¬ P i x := by
    apply D.ind (r:=fun n => Big M U fun x => ∀ i, i < n → ¬ P i x) _
      (u.all fun _ _ i l => (lt0 _ l).elim) _ n
    · apply dBig
      apply D.allN
      exact ((Num.norm (V.last _)).lt (Num.norm (V.root M)).up.up).imp
        (d (Num.norm (V.last _)) (V.last _).up).neg
    · intro i ih
      by_cases h : ∃ y, P i y
      · obtain ⟨y,hy⟩ := h
        apply u.combine ih (free y)
        intro x _ a b j l
        rcases ltS.mp l with rfl|t
        · exact fun e => b (unique _ _ _ e hy)
        · exact a j t
      · apply u.mono ih
        intro x _ a j l
        rcases ltS.mp l with rfl|t
        · exact fun e => h ⟨x,e⟩
        · exact a j t
  let R := fun x y => ∃ i, P i x ∧ ∀ j, j < S i → ¬ P j y
  have r := c.test u R (by
    unfold R
    repeat' first | with_reducible apply d | with_reducible apply vFirst |
      with_reducible apply vSecond | fo882)
  apply (u.decide (p:=fun x => ∃ i, P i x)
    (by apply D.exN; exact d (Num.norm (V.last _)) (V.root _).up)).resolve_left
  intro g
  have a := r.mp (u.mono g fun x _ h => by
    obtain ⟨i,hi⟩ := h
    exact u.mono (init (S i)) fun _ _ v => ⟨i,hi,v⟩)
  obtain ⟨y,_,⟨i,hi⟩,v⟩ := u.witness (u.combine g a (r:=fun y => (∃ i, P i y) ∧ Big M U
    (fun x => R x y)) (fun _ _ => And.intro))
  obtain ⟨_,_,z⟩ := u.witness (u.combine (init i) v (r:=fun _ => False) (by
    rintro x _ h ⟨j,k,l⟩
    rcases split_lt j i with q|q
    · exact h j q k
    · exact l i (ltS.mpr q) hi))
  exact z

/-- Every fixed E0 class is avoided on a coded dense G-delta set. -/
theorem residual_avoid (a : Real M) : Comeager M fun x => cls x ≠ cls a := by
  let P := fun z => ∃ i w j : N M, asN M z = cp i w ∧ i ≤ j ∧ j < lo w ∧
    bool (look w j) ≠ bit a j
  have d : D (base M) P := by unfold P bit; fw
  obtain ⟨O,e⟩ := sep M.omega d
  let o : Real M := ⟨O,fun _ h => ((e _).mp h).1⟩
  have spec (n w : N M) : M.mem (cp n w).v o.v ↔
      ∃ j, n ≤ j ∧ j < lo w ∧ bool (look w j) ≠ bit a j := by
    change M.mem _ O ↔ _
    rw [e,and_iff_right (cp n w).ok]
    unfold P; rw [asN_v]
    refine ⟨?_,fun ⟨j,h⟩ => ⟨n,w,j,rfl,h⟩⟩
    rintro ⟨i,v,j,t,h⟩
    obtain ⟨rfl,rfl⟩ := cp_inj t
    exact ⟨j,h⟩
  refine ⟨o,fun n k x => ?_,fun x h u => ?_⟩
  · let j := plus n k
    let f := fun i => if i < j then bit x i else if bit a i = 0 then 1 else 0
    have b : Inside f := by apply graph_exists; unfold f bit; fw
    let y := tape f
    let w := tab (S j) (bit y)
    have dif : bit y j ≠ bit a j := by
      rw [show bit y j = bool (f j) from b.bit_tape j]
      unfold f
      simp only [ir,ite_false]
      by_cases t : bit a j = 0
      · simp [t,nz]
      · simp [t,Ne.symm t]
    refine ⟨y,fun i hi => ?_,w,(spec _ _).mpr ⟨j,leP _ _,?_,?_⟩,fun i hi => ?_⟩
    · rw [show bit y i = bool (f i) from b.bit_tape i]
      have u : i < j := tll hi (leQ n k)
      simp only [f,ite_eq_left u,bit_bool]
    · rw [show lo w = S j from lo_tab _ _]; exact next _
    · rw [show look w j = bit y j from look_tab (bitIn y) (next _),bit_bool]
      exact dif
    · rw [show lo w = S j from lo_tab _ _] at hi
      rw [show look w i = bit y i from look_tab (bitIn y) hi,bit_bool]
  · obtain ⟨n,k⟩ := (cls_eq x a).mp u
    obtain ⟨w,t,l⟩ := h n
    obtain ⟨j,p,q,r⟩ := (spec _ _).mp t
    exact r ((l j q).symm.trans (k j p))

theorem cat_free {K} (k : CategoryQ M K) (p : M.obj) : Big M K fun x => x ≠ p := by
  by_cases hp : M.mem p (Q M)
  · obtain ⟨a,rfl⟩ := (q_spec _).mp hp
    obtain ⟨b,e⟩ := sep (Q M) (p:=fun x => x ≠ cls a)
      ((V.root M).eq (V.const _)).neg
    have s : M.sub b (Q M) := fun _ h => ((e _).mp h).1
    have t : (fun z : Real M => M.mem (cls z) b) = fun z => cls z ≠ cls a := by
      funext z
      exact propext ((e _).trans (and_iff_right ((q_spec _).mpr ⟨_,rfl⟩)))
    exact ⟨b,(k.2 b s).mpr (by rw [t]; exact residual_avoid a),fun _ h => ((e _).mp h).2⟩
  · exact k.1.all fun _ hx h => hp (h ▸ hx)
end IU882
