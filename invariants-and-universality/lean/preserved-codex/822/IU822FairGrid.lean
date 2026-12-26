import IU822FairBounds

namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code Budget MeasureLimits CodeChoice 
noncomputable section
universe u
variable {M : Type u} [L.Structure M]


variable {h : M ⊨ zf}

theorem grid {d : Num h} (_hd : 0 < d) (P : M → Prop)
    (hP : (Set.univ : Set M).Definable₁ L {a | P a})
    (h0 : P (0 : Num h).val) (hd' : ¬P d.val) :
    ∃ a : Num h, P a.val ∧ ¬P a.next.val := by
  by_contra hn
  apply hd'
  refine zf_induction h hP ?_ ?_ d.val d.ok
  · intro z hz
    exact zf_zero_unique h (Num.is_zero h) hz ▸ h0
  · intro i j hi ih hij
    let a : Num h := ⟨i,hi⟩
    have hnext : P a.next.val := Classical.byContradiction fun hn' => hn ⟨a,ih,hn'⟩
    exact zf_succ_unique h a.is_next hij ▸ hnext

theorem grid_step {d : Num h} (hd : 0 < d) (a : Num h) :
    (⟨a.next,d,hd⟩ : Q h) ≤ (⟨a,d,hd⟩ : Q h) + ⟨1,d,hd⟩ := by
  have he := (Q.add_same a 1 hd).2
  rw [Num.succ_one] at he
  exact he

theorem grid_zero {d a : Num h} (hd : 0 < d) (ha : zero a.val) :
    (⟨a,d,hd⟩ : Q h) ≤ 0 := by
  have ea : a = 0 := Num.ext (zf_zero_unique h ha (Num.is_zero h))
  change a * 1 ≤ 0 * d
  rw [ea,zero_mul,zero_mul]

theorem no_large {d : Num h} (hd : 0 < d) : (1 : Q h) ≤ (⟨d,d,hd⟩ : Q h) := by
  change 1 * d ≤ d * 1
  rw [one_mul,mul_one]

theorem low_threshold {X : M} (hx : cantorSubset X) {e : Q h} (he : 0 < e) :
    ∃ t : Q h, (t = 0 ∨ below X t) ∧ coverQ X (t+e) := by
  obtain ⟨f,hf,hff⟩ := Q.small_twice he
  obtain ⟨d,hd,hdf⟩ := Q.recip_small hf
  have hP : (Set.univ : Set M).Definable₁ L {a | downAt X a d.val} :=
    parameters (M := M) (n := 2) (k := 1)
      (ddownAt (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inr 0) (.inl 1)) ![X,d.val]
  have hd' : ¬ downAt X d.val d.val := by
    rintro (hz|hl)
    · exact Num.nz hd hz
    · exact (show below X (⟨d,d,hd⟩ : Q h) from hl).not_cover
        ((cover_one h hx).increase (no_large hd))
  obtain ⟨a,ha,hn⟩ := grid hd (fun a => downAt X a d.val) hP (.inl (Num.is_zero h)) hd'
  let x : Q h := ⟨a,d,hd⟩
  let y : Q h := ⟨a.next,d,hd⟩
  have hfe : f < e := lt_trans (by simpa using Q.add_lt_add_iff_left f |>.mpr hf) hff
  have hxy : y < x + e :=
    lt_of_le_of_lt (grid_step hd a) ((Q.add_lt_add_iff_left x).mpr (lt_trans hdf hfe))
  have hcov : coverQ X (x+e) := Classical.byContradiction fun hn' =>
    hn (.inr (show below X y from below_iff.mpr ⟨x+e,hxy,hn'⟩))
  rcases ha with hz|hl
  · exact ⟨0,.inl rfl,hcov.increase (Q.add_le_add (grid_zero hd hz) le_rfl)⟩
  · exact ⟨x,.inr hl,hcov⟩

theorem cap_grid (U : M) {e : Q h} (he : 0 < e) :
    ∃ t : Q h, (t = 0 ∨ ∃ C, ∃ q : Q h, wt C q ∧ sub C U ∧ t < q) ∧ capQ U (t+e) := by
  obtain ⟨d,hd,he'⟩ := Q.recip_small he
  have hP : (Set.univ : Set M).Definable₁ L {a | reached U a d.val} :=
    parameters (M := M) (n := 2) (k := 1)
      (dreached (α := Fin 2 ⊕ Fin 1) (.inl 0) (.inr 0) (.inl 1)) ![U,d.val]
  have hd' : ¬ reached U d.val d.val := by
    rintro (hz|⟨C,u,v,hm,hs,ht⟩)
    · exact Num.nz hd hz
    · exact ((cap_one h U).increase (no_large hd)) C u v hm hs ht
  obtain ⟨a,ha,hn⟩ := grid hd (fun a => reached U a d.val) hP (.inl (Num.is_zero h)) hd'
  let x : Q h := ⟨a,d,hd⟩
  let y : Q h := ⟨a.next,d,hd⟩
  have hc : capQ U y := fun C u v hm hs ht => hn (.inr ⟨C,u,v,hm,hs,ht⟩)
  have hc' := hc.increase (show y ≤ x+e from
    le_trans (grid_step hd a) (Q.add_le_add le_rfl he'.le))
  rcases ha with hz|⟨C,u,v,hm,hs,ht⟩
  · exact ⟨0,.inl rfl,hc'.increase (Q.add_le_add (grid_zero hd hz) le_rfl)⟩
  · let q := ratOf h (mass.typed h hm).1
    exact ⟨x,.inr ⟨C,q,hm,hs,(x.ratio_iff q).mp ht⟩,hc'⟩

end
end IU822Internal.Fair
