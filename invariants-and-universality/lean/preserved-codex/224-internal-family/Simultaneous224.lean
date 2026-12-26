import Layout224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

open IU863
variable [Logic M] [Moves M] {T U : M.obj}

theorem simultaneous (ad : AD M) (u : UF M T U) {F : M.obj → M.obj}
    (v : V (base M) F) :
    ∃ C, M.mem C U ∧ ∀ t, M.mem t C → ∀ n : N M, M.sub (F n.v) T →
      (M.mem t (F n.v) ↔ M.mem (F n.v) U) := by
  let R := graph M M.omega F
  let A := graph M T fun t => onSet M M.omega fun n => M.mem t (read M R n)
  have w : V (base M) (fun t => onSet M M.omega fun n => M.mem t (read M R n)) := by
    apply setV; code224
  have eq (t) (ht : M.mem t T) (n : N M) :
      M.mem n.v (read M A t) ↔ M.mem t (F n.v) := by
    rw [show read M A t = _ from lookup w ht,
      on_iff _ (p:=fun z => M.mem t (read M R z)) (by code224),and_iff_right n.ok]
    unfold R; rw [lookup v n.ok]
  obtain ⟨C,c,h⟩ := common ad u A
  refine ⟨C,c,fun t ht n hn => ?_⟩
  have a : col M T A n.v = F n.v := by
    apply M.ext; intro x
    rw [col,on_iff _ (Logic.mem (Logic.fixed n.v) (Logic.get (Logic.fixed A) Logic.root))]
    exact ⟨fun ⟨r,s⟩ => (eq x r n).mp s,fun r => ⟨hn _ r,(eq x (hn _ r) n).mpr r⟩⟩
  have z := h t ht n
  rwa [eq _ (u.sub _ c _ ht) n,a] at z

variable [Computation M] [Dyadic M] {I G a e J H b d f : M.obj}

theorem countable_transfer (ad : AD M) (u : UF M T U)
    (ha : Maps M I (M.power M.omega) a) (ex : Exact M I G a e J H b d T U f)
    (E : M.obj) (hE : ∀ n : N M, M.sub (read M E n.v) (orbits M J H)) :
    ∃ C, M.mem C U ∧ ∀ t, M.mem t C → ∀ n : N M,
      (AE (fun x : Real M => M.mem (sample M J H b (rows M J d x.v)) (read M E n.v)) ↔
       AE (fun x : Real M => M.mem (out M I G a f t (rows M I e x.v)) (read M E n.v))) := by
  let X := orbits M I G
  let L := dist M I G a e
  let B := fun n => inverse M (Cross M T X) f (read M E n)
  let F := fun n => large M T X L (B n)
  have p : V (base M) B := by unfold B inverse; apply setV; code224
  have v : V (base M) F := by
    unfold F large; apply setV; apply Logic.mem
    · apply sliceV; exact Logic.lift (Logic.lift p)
      exact Logic.last _
    exact Logic.fixed _
  obtain ⟨C,c,k⟩ := simultaneous ad u v
  refine ⟨C,c,fun t ht n => ?_⟩
  have tt := u.sub _ c t ht
  have r := k t ht n (fun _ h => ((large_mem _ _ _ _ _).mp h).1)
  have z : M.mem (read M E n.v) (dist M J H b d) ↔ M.mem (F n.v) U := by
    unfold Exact at ex
    rw [← ex,push_mem,and_iff_right (hE n),tensor_mem,
      and_iff_right (show M.sub (B n.v) (Cross M T X) from fun _ h => ((inv_mem _ _ _ _).mp h).1)]
  rw [dist_mem,and_iff_right (hE n)] at z
  refine z.trans (r.symm.trans ?_)
  unfold F; rw [large_mem,and_iff_right tt]
  rw [dist_mem,and_iff_right (show M.sub (slice M X (B n.v) t) X from
    fun _ h => ((slice_mem _ _ _ _).mp h).1)]
  apply iff_of_eq; apply congrArg (AE (M:=M)); funext x; apply propext
  have q : M.mem (sample M I G a (rows M I e x.v)) X :=
    (orbits_mem _ _ _).mpr ⟨_,draw_maps a _ ha (rows_maps _ _ _),rfl⟩
  rw [slice_mem,and_iff_right q,Sets.atPair]
  exact (inv_mem _ _ _ _).trans (and_iff_right ((cross_mem T X _ _).mpr ⟨tt,q⟩))

end IU224
