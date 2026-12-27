import IU881Error
/-! A finite stage at row n splices the front tape above the previous
cutoffs, leaving all later rows on the back tape. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO

def patch (f : Fn M) (j : N M) :=
  if j < f (lo j) then S (ev j) else ev j

def partialPatch (n w j : N M) :=
  if lo j < n then patch (look w) j else S (ev j)

def preview (n w : N M) (z : Real M) := selectBits (partialPatch n w) z

theorem patch_in {f : Fn M} (h : Inside f) : Inside (patch f) := by
  have j := Num.norm (V.root M)
  exact graph_exists (Num.cond (j.lt ((FnV.fixed h).call j.lo)) (j.add j).s (j.add j))

theorem partial_in (n w : N M) : Inside (partialPatch n w) :=
  graph_exists (by unfold partialPatch patch ev; fw)

theorem patch_inj (f : Fn M) (i j) (t : patch f i = patch f j) : i=j := by
  unfold patch at t
  split at t <;> split at t
  · exact odd_inj t
  · exact (ev_ne_odd _ _ t.symm).elim
  · exact (ev_ne_odd _ _ t).elim
  · exact ev_inj t

theorem previewV (u : Num A i) (v : Num A j) (a : RV A r) :
    RV A (fun t => preview (i t) (j t) (r t)) := by
  apply FnV.tape; apply FnV.call a.up.bit
  unfold partialPatch patch ev; fw

theorem preview_local {x y : Real M} (n w : N M) (e : Agree x y (ev m)) :
    Agree (frontTape x) (frontTape y) m ∧ Agree (preview n w x) (preview n w y) m := by
  constructor
  · intro j h
    rw [frontTape,frontTape,select_bit (ev_in M),select_bit (ev_in M)]
    exact e _ (trans (next _) (evlt h))
  · intro j h
    rw [preview,preview,select_bit (partial_in _ _),select_bit (partial_in _ _)]
    apply e
    unfold partialPatch patch
    split
    · split
      · exact evlt h
      · exact trans (next _) (evlt h)
    exact evlt h

theorem equal_rows_tail (I a H : M.obj) {x y : Real M}
    (t : ∀ i, ∃ n : N M, ∀ j, n ≤ j → bit (row M x i) j = bit (row M y i) j) :
    value M I a H x = value M I a H y := by
  apply congrArg (read M H)
  apply maps_ext (vector_maps _ _ _) (vector_maps _ _ _)
  intro j hj
  obtain ⟨n,e⟩ := t (asN M j)
  rw [vector_get _ _ hj,vector_get _ _ hj]
  exact (degree_eq _ _).mpr
    ⟨join_le (join_l _ _) ((tail_le n e).trans (join_r _ _)),
      join_le (join_l _ _) ((tail_le n (fun i hi => (e i hi).symm)).trans (join_r _ _))⟩

theorem row_bit (x : Real M) (i j : N M) : bit (row M x i) j = bit x (cp i j) := by
  unfold bit; rw [row_spec]

theorem preview_value (I a H : M.obj) (n w : N M) (z : Real M) :
    value M I a H (preview n w z) =
    value M I a H (mix n (backTape z) (frontTape z)) := by
  apply equal_rows_tail
  intro i; refine ⟨look w i,fun j hj => ?_⟩
  rw [row_mix,row_bit,preview,select_bit (partial_in _ _),partialPatch,lo_cp]
  by_cases u : i < n
  · rw [ite_eq_left u,ite_eq_left u,row_bit,frontTape,select_bit (ev_in _),
        patch,lo_cp,ite_eq_right (nlt (ll hj (cpR _ _)))]
  rw [ite_eq_right u,ite_eq_right u,row_bit,backTape,select_bit (odd_in _)]

theorem patch_value (I a H : M.obj) {f : Fn M} (d : Inside f) (z : Real M) :
    value M I a H (selectBits (patch f) z) = value M I a H (frontTape z) := by
  apply equal_rows_tail
  intro i; refine ⟨f i,fun j hj => ?_⟩
  rw [row_bit,row_bit,frontTape,select_bit (ev_in _),select_bit (patch_in d),
    patch,lo_cp,ite_eq_right (nlt (ll hj (cpR _ _)))]

end IU881.Freeze
