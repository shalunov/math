import IU881FlipPull
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

theorem joined_lengths (l : N M) :
    ∃ a b : N M, (∀ i, ev i < l ↔ i < a) ∧ (∀ i, S (ev i) < l ↔ i < b) := by
  have h {i j : N M} (v : j ≤ i) : ev j ≤ ev i := ll (monoL _ v) (monoR _ v)
  rcases parity l with ⟨j,rfl|rfl⟩
  · refine ⟨j,j,fun i => ⟨fun t => ?_,fun t => trans (next _) (evlt t)⟩,
      fun i => ⟨fun t => ?_,evlt⟩⟩
    · exact (split_lt i j).resolve_right (fun v => ir _ (tll t (h v)))
    exact (split_lt i j).resolve_right (fun v => ir _ (tll (trans (next _) t) (h v)))
  refine ⟨S j,j,fun i => ?_,fun i => ?_⟩
  · rw [ltS,ltS]
    exact ⟨fun t => (total i j).resolve_right (fun v => ir _ (tll (trans (next _) (evlt v)) t)),h⟩
  exact ⟨fun t => (split_lt i j).resolve_right (fun v => ir _ (tll t (monoS (h v)))),
    fun t => trans (evlt t) (next _)⟩

/-- A word in the interleaving is checked at the two actual projection
lengths, which differ by one when the length is odd. -/
theorem split_joined_word (w : N M) :
    ∃ u v : N M, ∀ r s : Real M, InCyl (join r s) w ↔ InCyl r u ∧ InCyl s v := by
  obtain ⟨a,b,h,k⟩ := joined_lengths (lo w)
  let t := unword w
  let r₀ := tape (fun i => bit t (ev i))
  let s₀ := tape (fun i => bit t (S (ev i)))
  have re (i : N M) : bit r₀ i = bit t (ev i) := by
    have v : Inside (fun i => bit t (ev i)) := graph_exists
      ((RV.const t).bit.call ((Num.norm (V.root M)).add (Num.norm (V.root M))))
    unfold r₀; rw [v.bit_tape]
    rcases two_bits t (ev i) with e|e <;> simp [e,IU823FO.bool,nz]
  have so (i : N M) : bit s₀ i = bit t (S (ev i)) := by
    have v : Inside (fun i => bit t (S (ev i))) := graph_exists
      ((RV.const t).bit.call ((Num.norm (V.root M)).add (Num.norm (V.root M))).s)
    unfold s₀; rw [v.bit_tape]
    rcases two_bits t (S (ev i)) with e|e <;> simp [e,IU823FO.bool,nz]
  refine ⟨Cyl r₀ a,Cyl s₀ b,fun r s => ?_⟩
  constructor
  · intro e
    have g := (unword_cyl w).same e
    exact ⟨(own r₀ a).transfer (by
      rw [Cyl,lo_tab]
      intro i l
      exact (re i).trans ((g _ ((h i).mpr l)).trans (join_spec r s i).1)),
      (own s₀ b).transfer (by
      rw [Cyl,lo_tab]
      intro i l
      exact (so i).trans ((g _ ((k i).mpr l)).trans (join_spec r s i).2))⟩
  rintro ⟨e,f⟩
  apply (unword_cyl w).transfer
  intro j l
  rcases parity j with ⟨i,rfl|rfl⟩
  · exact (re i).symm.trans ((agreeCyl e _ ((h i).mp l)).trans (join_spec r s i).1.symm)
  exact (so i).symm.trans ((agreeCyl f _ ((k i).mp l)).trans (join_spec r s i).2.symm)

end IU881.Freeze
