import S223Rebase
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
open IU221FO Path

/-- The single row has the raw fair law, not just the law of one
stripe of a longer tape. Reindex every paid site by the actual pairing. -/
theorem tape_iff (P : Real M → Prop) :
    AE M P ↔ Typical M M.omega (fun r => P (flatten M r)) := by
  constructor
  · intro h k
    obtain ⟨a,l,w,u,t,x,b,s,g⟩ := h k
    obtain ⟨v,hv⟩ := seq_exists M (f:=fun z => (lo (val M t z)).v) (by cp223)
    obtain ⟨q,hq⟩ := seq_exists M (f:=fun z => (hi (val M t z)).v) (by cp223)
    have eq (i) : val M q i = hi (val M t i) := by rw [val,hq,asN_v]
    refine ⟨a,l,w,v,q,x,b,?_,?_⟩
    · intro j hj
      refine ⟨fun m _ => by rw [hv]; exact (lo _).ok,?_⟩
      intro m n hm hn e f
      rw [hv,hv] at e
      rw [eq,eq] at f
      apply (s j hj).2 m n hm hn
      · exact (single_mem.mp ((s j hj).1 m hm)).trans (single_mem.mp ((s j hj).1 n hn)).symm
      exact (unpair_all _).symm.trans (by rw [N.ext e,f,unpair_all])
    intro r _ hr
    let F := fun _ : M.obj => flatten M r
    have df : RV (base M) F := RV.const _
    have H : ¬P (row M (rowsOf M (single M M.empty) F) M.empty) := by
      rwa [row_rowsOf df (single_mem.mpr rfl)]
    obtain ⟨j,hj,d⟩ := g _ (rows_rowsOf df) H
    refine ⟨j,hj,fun m hm => ?_⟩
    have z := d m hm
    rw [row_rowsOf df ((s j hj).1 m hm)] at z
    unfold F at z
    rw [flatten_bit] at z
    rwa [hv,eq]
  intro h k
  obtain ⟨a,l,w,u,t,x,b,s,g⟩ := h k
  obtain ⟨v,hv⟩ := seq_exists M (f:=fun _ => M.empty) (by fo)
  obtain ⟨q,hq⟩ := seq_exists M (f:=fun z =>
    (cp (serial M (ident M) (read M u z.v)) (val M t z)).v) (by unfold serial; cp223)
  have eq (i) : val M q i = cp (serial M (ident M) (read M u i.v)) (val M t i) := by
    rw [val,hq,asN_v]
  refine ⟨a,l,w,v,q,x,b,?_,?_⟩
  · intro j hj
    refine ⟨fun m _ => by rw [hv]; exact single_mem.mpr rfl,?_⟩
    intro m n hm hn _ f
    rw [eq,eq] at f
    have e := site_inj (id_emb M) ((s j hj).1 m hm) ((s j hj).1 n hn) f
    exact (s j hj).2 m n hm hn e.1 e.2
  intro r _ hr
  obtain ⟨j,hj,d⟩ := g _ (sample_rows M.omega (ident M) (row M r M.empty))
    (by dsimp only; rwa [unwind])
  refine ⟨j,hj,fun m hm => ?_⟩
  have z := d m hm
  rw [sample_bit ((s j hj).1 m hm)] at z
  rwa [hv,eq]

theorem raw_law (ad : AD M) {P : Real M → Prop} (d : IU821FO.Region M P) :
    AE M P ↔ Dyadic.Vanishes (fun x => ¬P x) := by
  let F := fun r => ¬P (flatten M r)
  have e : (fun x => F (sample M.omega (ident M) x)) = fun x => ¬P x := by
    funext x; unfold F; rw [unwind]
  have p : IU821FO.Region M (fun x => F (sample M.omega (ident M) x)) := by
    rw [e]; exact fun u => (d u).neg
  have z := Dyadic.sample_null ad (P:=F) (id_emb M) p
  rw [e] at z
  exact (tape_iff P).trans z

theorem outside_small (ad : AD M) {B : Real M} (b : IU821FO.Small B) :
    AE M (fun x => ¬IU821FO.AllOpen B x) := by
  apply (raw_law ad (fun u => (IU821FO.allOpenD (RV.const B) u).neg)).mpr
  exact fun n => ⟨B,b n,fun _ h => not_not.mp h n⟩

end IU223FO.Slice
