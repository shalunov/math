import IU891Sections

/-! Exact readback, deletion of unused values and the permissible
regions for random permutations of a matching. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k : N M}
variable {p x y B C E : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


variable {W T : Word M} {R s t q : M.obj}

theorem random_strict (a : Matching W T R C) (h : T.site i s) (l : T.site j t) (e : i < j) :
    whichBlock R i s < whichBlock R j t := by
  have b := llt (Sle.mpr e) l.1
  have c : T.cat (S i) := ⟨b,fun u => (T.alternating _ b).mp u h.2.1⟩
  have g : S i < j := (Sle.mpr e).resolve_left fun z => c.2 (z.symm ▸ l.2.1)
  exact trans ((a.order i s _ h c).1 (next _)) ((a.order j t _ l c).2 g)

theorem category_strict (a : Matching W T R C) (h : T.cat i) (l : T.cat j) (e : i < j) :
    whichCat C i < whichCat C j := by
  have b := llt (Sle.mpr e) l.1
  have c := (T.alternating _ b).mpr h.2
  obtain ⟨s,hs⟩ := (T.random (S i) b c).nonempty
  have z : T.site (S i) s := ⟨b,c,hs⟩
  have g : S i < j := (Sle.mpr e).resolve_left fun eq => l.2 (eq ▸ c)
  exact trans ((a.order _ _ _ z h).2 (next _)) ((a.order _ _ _ z l).1 g)

/-- All rows going to the same random block lie on one side of each
retained category. This includes rows from disconnected input blocks. -/
theorem same_interval (a : Matching W T R C) (h : T.site i s) (l : T.site i t) (c : T.cat j) :
    (whichBlock R i s < whichCat C j ∧ whichBlock R i t < whichCat C j) ∨
    (whichCat C j < whichBlock R i s ∧ whichCat C j < whichBlock R i t) := by
  rcases total i j with (eq|b)|b
  · exact (c.2 (eq ▸ h.2.1)).elim
  · exact .inl ⟨(a.order _ _ _ h c).1 b,(a.order _ _ _ l c).1 b⟩
  · exact .inr ⟨(a.order _ _ _ h c).2 b,(a.order _ _ _ l c).2 b⟩

theorem same_row_block (a : Matching W T R C) (h : T.site i s) (l : T.site j t)
    (eq : whichBlock R i s = whichBlock R j t) : i = j :=
  anti ((total i j).resolve_right fun e => ne_of_lt (random_strict a l h e) eq.symm)
    ((total j i).resolve_right fun e => ne_of_lt (random_strict a h l e) eq)

theorem forward_ignores_unused (a : Matching W T R C) (hp : M.mem p W.outcomes)
    (hq : M.mem q W.outcomes)
    (cats : ∀ i, T.cat i → read M p (whichCat C i).v = read M q (whichCat C i).v)
    (rows : ∀ i t, T.site i t →
      read M (read M p (whichBlock R i t).v) (whichRow R i t) =
      read M (read M q (whichBlock R i t).v) (whichRow R i t)) :
    read M (forward W T R C) p = read M (forward W T R C) q := by
  have b := (mem_tuples T.w T.n _).mp ((forward_maps a).2 p hp)
  have d := (mem_tuples T.w T.n _).mp ((forward_maps a).2 q hq)
  apply tup_ext T.w b d
  intro i hi
  by_cases u : M.mem i.v T.tags
  · have v := T.random _ hi u
    have m := b.2 i hi
    have n := d.2 i hi
    rw [v.domain,mem_vectors] at m n
    apply maps_ext m n
    intro t ht
    have h : T.site i t := ⟨hi,u,ht⟩
    rw [forward_random W C R hp h,forward_random W C R hq h,rows _ _ h]
  · have h : T.cat i := ⟨hi,u⟩
    rw [forward_category W C R hp h,forward_category W C R hq h,cats _ h]

theorem forward_cat_law (a : Matching W T R C) (h : T.cat j)
    {P : M.obj → Prop} (d : D (base M) P) :
    Big M W.full (fun q => P (read M (read M (forward W T R C) q) j.v)) ↔
      Big M (law T.w j) P := by
  have b := (a.category _ h).2.2
  have c := W.category _ b.1 b.2
  have m := coord_map W.valid b.1
  have e := (keep_event (wordUltra W.valid) (W.valid _ b.1).2 m d).symm
  apply Iff.trans (b:=Big M (law W.w (whichCat C j)) P)
  · apply Iff.trans _ e
    apply big_congr (wordUltra W.valid)
    intro x hx
    rw [forward_category W C R (show M.mem x W.outcomes from hx) h,
      coord,rd_graph ((V.root M).rd (V.const _)) hx]
  exact (cat_event c d).trans (cat_event (T.category _ h.1 h.2) d).symm

/-- The exact random marginal of the forward graph, before any
measure-theoretic change of the tape coordinate. -/
theorem forward_row_law (a : Matching W T R C) (h : T.site j t) (B : M.obj) :
    Big M W.full (fun q => M.mem (read M (read M (read M (forward W T R C) q) j.v) t) B) ↔
      Fair M (fun z => M.mem (degree
        (join (T.par j t) (row M z (asN M (whichRow R j t))))) B) := by
  have b := (a.random j t h).2.2
  have c := W.random _ b.1.1 b.1.2.1
  let P := fun x => M.mem (attachDegree (T.par j t) (read M x (whichRow R j t))) B
  have d : D (base M) P := (attachV (RV.const _) ((V.root M).rd (V.const _))).mem (V.const _)
  have e := (keep_event (wordUltra W.valid) (W.valid _ b.1.1).2 (coord_map W.valid b.1.1) d).symm
  apply Iff.trans (b:=Big M (law W.w (whichBlock R j t)) P)
  · apply Iff.trans _ e
    apply big_congr (wordUltra W.valid)
    intro x hx
    unfold P
    rw [forward_random W C R (show M.mem x W.outcomes from hx) h,
      coord,rd_graph ((V.root M).rd (V.const _)) hx]
  rw [coins_event W.valid b.1.1 c d]
  apply fair_congr
  intro z
  have hm : M.mem (whichRow R j t) (read M W.indices (whichBlock R j t).v) := b.1.2.2
  unfold P
  rw [vector_get _ _ hm]
  exact iff_of_eq (congrArg (fun x => M.mem x B) (attach_translate b.2 (row M z (asN M (whichRow R j t)))))

end IU891.Ordered
