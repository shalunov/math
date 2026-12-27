import S223Bits
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

/-- Transfer the original prefix budget without changing payments or lengths.
Only the row and bit arrays change. -/
theorem merge_iff (P : Real M → Prop) :
    AE M P ↔ Typical M (two M) (fun r => P (merge M r)) := by
  constructor
  · intro h k
    obtain ⟨a,l,w,u,t,x,b,s,g⟩ := h k
    obtain ⟨v,hv⟩ := seq_exists M (f:=fun z => side (val M t z))
      (by unfold side div2 toggle; fx)
    obtain ⟨q,hq⟩ := seq_exists M (f:=fun z => (idx (val M t z)).v)
      (by unfold idx div2 toggle; fx)
    have eq (i) : val M q i = idx (val M t i) := by rw [val,hq,asN_v]
    refine ⟨a,l,w,v,q,x,b,?_,?_⟩
    · intro j hj
      refine ⟨fun m _ => by rw [hv]; exact (decomp _).1,?_⟩
      intro m n hm hn e f
      rw [hv,hv] at e
      rw [eq,eq] at f
      apply (s j hj).2 m n hm hn
      · exact (single_mem.mp ((s j hj).1 m hm)).trans (single_mem.mp ((s j hj).1 n hn)).symm
      exact (decomp _).2.symm.trans (by rw [e,f,(decomp _).2])
    intro r _ hr
    let F := fun _ : M.obj => merge M r
    have df : RV (base M) F := by unfold F; cp223
    have H : ¬P (row M (rowsOf M (single M M.empty) F) M.empty) := by
      rwa [row_rowsOf df (single_mem.mpr rfl)]
    obtain ⟨j,hj,d⟩ := g _ (rows_rowsOf df) H
    refine ⟨j,hj,fun m hm => ?_⟩
    have z := d m hm
    rw [row_rowsOf df ((s j hj).1 m hm)] at z
    unfold F at z
    rw [merge_bit] at z
    rwa [hv,eq]
  intro h k
  obtain ⟨a,l,w,u,t,x,b,s,g⟩ := h k
  obtain ⟨v,hv⟩ := seq_exists M (f:=fun _ => M.empty) (by fo)
  obtain ⟨q,hq⟩ := seq_exists M (f:=fun z => (index (read M u z.v) (val M t z)).v)
    (by unfold index ev; cp223)
  have eq (i) : val M q i = index (read M u i.v) (val M t i) := by rw [val,hq,asN_v]
  refine ⟨a,l,w,v,q,x,b,?_,?_⟩
  · intro j hj
    refine ⟨fun m _ => by rw [hv]; exact single_mem.mpr rfl,?_⟩
    intro m n hm hn _ f
    rw [eq,eq] at f
    have e := reindex ((s j hj).1 m hm) (val M t (cp j m))
    rw [f] at e
    have y := reindex ((s j hj).1 n hn) (val M t (cp j n))
    exact (s j hj).2 m n hm hn (e.1.symm.trans y.1) (e.2.symm.trans y.2)
  intro r _ hr
  have df := halveD (row M r M.empty)
  obtain ⟨j,hj,d⟩ := g _ (rows_rowsOf df) (by dsimp only; rwa [recover])
  refine ⟨j,hj,fun m hm => ?_⟩
  have z := d m hm
  rw [row_rowsOf df ((s j hj).1 m hm),halve_bit] at z
  rwa [hv,eq]

theorem sections_two (ad : AD M) (P : Real M → Real M → Prop)
    (d : D (base M) (fun r => P (row M r (left M)) (row M r (right M)))) :
    Typical M (two M) (fun r => P (row M r (left M)) (row M r (right M))) ↔
      AE M (fun x => AE M (P x)) := by
  have s : M.sub (single M (left M)) (two M) :=
    fun _ h => (single_mem.mp h).symm ▸ ml M
  rw [section_iff (sections_of_ad M ad) (ct M) s (split_two M) d,ae_at (left M)]
  apply typical_congr
  intro r _
  rw [ae_at (right M)]
  apply typical_congr
  intro t _
  rw [splice_at (ml M),splice_at (mr M),single_mem,single_mem,ite_eq_left rfl,ite_eq_right (neq M)]

theorem join_law (ad : AD M) (P : Real M → Prop)
    (d : D (base M) (fun r => P (merge M r))) :
    AE M P ↔ AE M (fun x => AE M (fun y => P (join x y))) :=
  (merge_iff P).trans (sections_two ad (fun x y => P (join x y)) d)

theorem exchange (ad : AD M) (P : Real M → Real M → Prop)
    (d : D (base M) (fun r => P (row M r (left M)) (row M r (right M))))
    (h : AE M (fun x => AE M (P x))) : AE M (fun y => AE M (fun x => P x y)) := by
  have s : M.sub (single M (left M)) (two M) :=
    fun _ u => (single_mem.mp u).symm ▸ ml M
  have f := split_two M
  have v := (section_iff (sections_of_ad M ad) (ct M) (retained f) (swap_part s f) d).mp
    ((sections_two ad P d).mpr h)
  rw [ae_at (right M)]
  apply v.imp
  intro r _ u
  rw [ae_at (left M)]
  apply u.imp
  intro t _ e
  rw [splice_at (ml M),splice_at (mr M),single_mem,single_mem,
    ite_eq_left rfl,ite_eq_right (neq M).symm] at e
  exact e

end IU223FO.Slice
