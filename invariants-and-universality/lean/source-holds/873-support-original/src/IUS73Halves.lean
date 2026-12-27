import IUS73Incidence
/-! Passing from a diffuse, non-dominating singleton slice to the
fixed-parameter decoding problem. Both halves of the fair real are used. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

variable {K : M.obj} {c : Real M}
theorem swap_fair {P : Real M → Prop} (p : Fair M P) :
    Fair M fun t => P (join (freshTape t) (arrayTape t)) := by
  have e (t : Real M) : (swapSlots M M.omega).sample t =
      join (freshTape t) (arrayTape t) := by
    rw [← join_split ((swapSlots M M.omega).sample t),swap_left,swap_right,pairMix]
    have q (x y : Real M) : mix M.omega x y = y := by
      apply Real.by_bit; intro i
      rw [mix_bit,ite_eq_left i.ok]
    rw [q,q]
  have h := ((swapSlots M M.omega).fair_equiv _).mpr p
  simpa only [e] using h

theorem draw_swap (K : M.obj) (c x y : Real M) :
    draw K c (join x y) = draw K c (join y x) := by
  have h := (degree_eq (join x y) (join y x)).mpr
    ⟨join_le (join_r _ _) (join_l _ _),join_le (join_r _ _) (join_l _ _)⟩
  have q := (degree_eq _ _).mp h
  exact congrArg (read M K) ((degree_eq _ _).mpr
    ⟨join_le (join_l _ _) (q.1.trans (join_r _ _)),
      join_le (join_l _ _) (q.2.trans (join_r _ _))⟩)

theorem draw_split (K : M.obj) (c x y : Real M) :
    draw K c (join x y) = draw K (join c x) y := by
  apply congrArg (read M K)
  apply (degree_eq _ _).mpr
  exact ⟨join_le ((join_l _ _).trans (join_l _ _))
    (join_le ((join_r _ _).trans (join_l _ _)) (join_r _ _)),
    join_le (join_le (join_l _ _) ((join_l _ _).trans (join_r _ _)))
      ((join_r _ _).trans (join_r _ _))⟩

theorem draw_stable (K : M.obj) (c : Real M) {x y : Real M} (h : EventuallySame x y) :
    draw K c x = draw K c y := by
  obtain ⟨n,r⟩ := h
  exact congrArg (read M K) (joined_equal c x y n r)

theorem draw_base {c d : Real M} (u : degree c = degree d) (K : M.obj) (y : Real M) :
    draw K c y = draw K d y :=
  congrArg (read M K) (join_respects u y)

def constantPart (K : M.obj) (c t : Real M) :=
  Fair M fun y => draw K (join c (arrayTape t)) y = draw K c t

theorem partD (K : M.obj) (c : Real M) : Region M (constantPart K c) := by
  intro Δ B x v
  apply fairD
  intro Δ₁ B₁ l y u w
  let p := v.pull u
  exact (drawV (V.const _) (joinV (RV.const c) ((evenSlots M).sampleV p)) w).eq
    (drawV (V.const _) (RV.const c) p)

theorem part_stable (K : M.obj) (c : Real M) : TailStable (constantPart K c) := by
  intro x y e h
  obtain ⟨n,t⟩ := sample_same (evenSlots M) e
  have d := joined_equal c (arrayTape x) (arrayTape y) n t
  apply fair_mono h
  intro z l
  rw [← draw_base d,← draw_stable K c e,l]

theorem diffuse_half (ad : AD M) (a₀ : Atomless K c) :
    Fair M fun x => Atomless K (join c x) := by
  have q : Fair M (fun t => ¬constantPart K c t) := by
    apply (zero_one ad (partD _ _) (part_stable _ _)).resolve_left
    intro p
    have s := sections ad (P:=fun t => constantPart K c t ∧
        constantPart K c (join (freshTape t) (arrayTape t)))
      (fun t => (partD K c t).and
        (partD K c (joinV ((oddSlots M).sampleV t) ((evenSlots M).sampleV t))))
      (fair_both p (swap_fair p))
    obtain ⟨x,v⟩ := fair_nonempty s
    obtain ⟨y,h,_⟩ := fair_nonempty v
    simp only [constantPart,(split_join _ _).1] at h
    let B := draw K c (join x y)
    have r := sections ad (P:=fun t => draw K c t ≠ B)
      (fun t => ((drawV (V.const K) (RV.const c) t).eq (V.const B)).neg) (a₀ B)
    obtain ⟨z,⟨⟨_,l⟩,u⟩,t⟩ := fair_nonempty (fair_both (fair_both v h) r)
    simp only [constantPart,(split_join _ _).1,(split_join _ _).2] at l
    obtain ⟨w,b,d⟩ := fair_nonempty (fair_both l t)
    apply d
    rw [draw_split,b,draw_swap K c z x,draw_split,u]
  have v := sections ad (P:=fun t => ¬constantPart K c t) (fun t => (partD _ _ t).neg) q
  apply fair_mono v
  intro x r B
  let P := fun y => draw K (join c x) y = B
  have s : TailStable P := fun _ _ h l => (draw_stable _ _ h).symm.trans l
  apply (zero_one ad (P:=P)
    (fun y => (drawV (V.const _) (RV.const _) y).eq (V.const _)) s).resolve_left
  intro bad
  obtain ⟨y,h,u⟩ := fair_nonempty (fair_both r bad)
  apply h
  rw [constantPart,(split_join _ _).1,draw_split,u]
  exact bad

theorem missing_half (ad : AD M)
    (h : Fair M fun z => ¬Below (join c z) (draw K c z)) :
    Fair M fun x => Fair M fun y => ¬Below (join c x) (draw K (join c x) y) := by
  let P := fun t => Below (join c (arrayTape t)) (draw K c t)
  have d : Region M P := fun t => belowD (joinV (RV.const c) ((evenSlots M).sampleV t))
    (drawV (V.const _) (RV.const _) t)
  have s : TailStable P := by
    intro x y e v z r
    obtain ⟨n,t⟩ := sample_same (evenSlots M) e
    have u := joined_equal c (arrayTape x) (arrayTape y) n t
    exact ((degree_eq _ _).mp u).2.trans (v z (r.trans (draw_stable K c e).symm))
  have q : Fair M (fun t => ¬P t) := by
    apply (zero_one ad d s).resolve_left
    intro p
    obtain ⟨t,⟨u,v⟩,l⟩ := fair_nonempty (fair_both (fair_both p (swap_fair p)) h)
    unfold P at u v
    rw [(split_join _ _).1,draw_swap,join_split] at v
    apply l
    intro z g
    have w := (join_iff _ _ _).mp (u z g)
    have b := (join_iff _ _ _).mp (v z g)
    exact join_le w.1 (by rw [← join_split t];exact join_le w.2 b.2)
  have f := sections ad (P:=fun t => ¬P t) (fun t => (d t).neg) q
  simpa only [P,(split_join _ _).1,draw_split] using f
end IU873Support
