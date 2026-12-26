import IU311Compose
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000


variable {I ar L J len O P K g h w i t A : M.obj}

theorem twice_list {n : M.obj} (g h : M.obj)
    (ht : Vector M n t) (eq : read M ar i = n) :
    InList M ar L (twice M g h) i t w ↔
    InList M ar L (build M g) i (act M (build M h) n t) w := by
  rw [InList,InList,eq,act_twice _ _ ht]

theorem twice_occurs (bh : Bank M h) (occ : Occurs M I ar L (twice M g h) w) :
    Occurs M I ar L (build M g) w := by
  obtain ⟨j,hj,t,ht,it,hit⟩ := occ
  exact ⟨j,hj,_,act_vector bh ht,act_distinct bh ht it,(twice_list _ _ ht rfl).mp hit⟩

theorem first_win (occ : Occurs M I ar L (build M g) w)
    (sm : Small M A) (sup : Support M I ar L (build M g) w A) : Win M A := by
  obtain ⟨i,hi,t,ht,it,hit⟩ := occ
  refine ⟨sm,fun x hx => ?_⟩
  obtain ⟨j,hj,e⟩ := (sup _).mp hx _ hi _ ht it hit
  exact (ht.2 _ hj).sub _ e

theorem twice_seen (bh : Bank M h) (sup : Support M I ar L (build M g) w A)
    (hi : M.mem i I) (ht : Vector M (read M ar i) t) (it : Injects M (read M ar i) t)
    (hit : InList M ar L (twice M g h) i t w) :
    ∀ r, M.mem r (Payload M h A) → Seen M (read M ar i) t r :=
  payload_seen bh ht fun _ hz =>
    (sup _).mp hz _ hi _ (act_vector bh ht) (act_distinct bh ht it)
      ((twice_list _ _ ht rfl).mp hit)

theorem twice_local (bh : Bank M h) (loc : Local M I ar L (build M g) w A) :
    Local M I ar L (twice M g h) w (Payload M h A) := by
  intro j hj t v ht hv it iv same agree
  rw [twice_list _ _ ht rfl,twice_list _ _ hv rfl]
  exact loc j hj _ _ (act_vector bh ht) (act_vector bh hv)
    (act_distinct bh ht it) (act_distinct bh hv iv)
    (fun c => (shape_preserved bh ht c).symm.trans ((same c).trans (shape_preserved bh hv c)))
    (payload_transport bh ht hv agree)

theorem twice_support (fam : Family M I ar L (Xh M)) (bh : Bank M h)
    (occ : Occurs M I ar L (twice M g h) w) (sup : Support M I ar L (build M g) w A)
    (loc : Local M I ar L (build M g) w A) :
    Support M I ar L (twice M g h) w (Payload M h A) := by
  intro r
  refine ⟨fun hr _ hi _ ht it hit => twice_seen bh sup hi ht it hit _ hr, fun all => ?_⟩
  obtain ⟨i,hi,t,ht,it,hit⟩ := occ
  obtain ⟨j,hj,hr⟩ := all i hi t ht it hit
  apply Classical.byContradiction
  intro no
  obtain ⟨v,hv,iv,same,miss,agree⟩ := remove_unmarked ht it (fam.2.2.2 i hi).1
    ((ht.2 j hj).sub _ hr) no (twice_seen bh sup hi ht it hit)
  exact miss (all i hi v hv iv ((twice_local bh loc i hi t v ht hv it iv same agree).mp hit))

theorem composed_support (mix : OnMixedCopy M I ar L J len O P K) (fam : Family M I ar L (Xh M))
    (bh : Bank M h) (occ : Occurs M I ar L (twice M (rawBank M P) h) w) :
    ∃ F, Small M F ∧ Support M I ar L (twice M (rawBank M P) h) w F ∧
      Local M I ar L (twice M (rawBank M P) h) w F := by
  obtain ⟨A,sm,sup,loc⟩ := actual_support_and_local mix fam (twice_occurs bh occ)
  exact ⟨_,(finite_payload bh sm).1,twice_support fam bh occ sup loc,twice_local bh loc⟩

end IU311Internal
