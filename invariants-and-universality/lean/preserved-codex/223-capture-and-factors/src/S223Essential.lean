import S223Result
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

theorem factor_contains (s : M.sub F I)
    (h : Typical M I (fun r => Output M I a Y r = Output M F a G r))
    (p : Positive M (extended M I) (changed M I a Y i)) : M.mem i F := by
  apply byContradiction
  intro n
  obtain ⟨r,_,v,t,w⟩ := Path.pos_exists (Path.pos_inter p (typical_pair
    (old_typical h) (new_typical h i)))
  apply v
  rw [t,w]
  unfold Output
  apply congrArg (read M G)
  apply draw_congr
  intro j hj
  rw [restrict_at (s _ hj),replace_at (s _ hj),
    ite_eq_right (show j ≠ i from fun e => n (e ▸ hj))]

theorem erase_null_change (ad : AD M) (c : CountableIn M I)
    (s : Factor M I a Y F) (i : M.obj)
    (h : Null M (extended M I) (changed M I a Y i)) :
    Factor M I a Y (erase M F i) := by
  obtain ⟨f,G,g,v⟩ := s
  have t := head_erase f i
  let P := fun r => Output M I a Y (restrict M I r) = Output M F a G (replaceRow M I i r)
  have u : Typical M (extended M I) P := by
    have q : Typical M (extended M I) (fun r => Output M I a Y (restrict M I r) =
      Output M I a Y (replaceRow M I i r)) := h
    exact (typical_pair q (new_typical v i)).imp (fun _ _ z => z.1.trans z.2)
  have l := extends_rows M I
  have j := comp_ext M I
  have z := (section_iff (sections_of_ad M ad) (ext_countable c)
    (show M.sub (single M I) (extended M I) from fun _ b => ((j _).mp b).1)
    (swap_part l j) (P:=P) (by unfold P Output replaceRow row; cp223)).mp u
  obtain ⟨w,_,p⟩ := witness (finite_countable (single_fin _ _)) z
  let b := rowsOf M F (fun _ => row M w I)
  have d : RV (base M) (fun _ => row M w I) := RV.const _
  have sub : M.sub (erase M F i) F := fun _ m => ((erase_spec _ _ _ _).mp m).1
  obtain ⟨L,y,eq⟩ := insert_map g sub a b
  refine ⟨t,L,y,?_⟩
  apply p.imp
  intro r _ e
  have k : restrict M I (splice M (extended M I) (single M I) w r) = r := by
    apply rows_eq (restricted _ _ _) (by assumption)
    intro m hm
    rw [restrict_at hm,splice_at (l _ hm),ite_eq_right (fun v => ((j _).mp v).2 hm)]
  unfold P at e
  rw [k] at e
  rw [e,eq]
  unfold Output
  apply congrArg (read M G)
  apply draw_congr
  intro m hm
  rw [replace_at (f.1 _ hm),splice_at hm,erase_spec]
  by_cases a : m = i
  · rw [ite_eq_left a,ite_eq_right (fun v => v.2 a),
      splice_at ((ext_mem M I I).mpr (.inr rfl)),ite_eq_left (single_mem.mpr rfl),row_rowsOf d hm]
  rw [ite_eq_right a,ite_eq_left ⟨hm,a⟩,splice_at (l _ (f.1 _ hm)),
    ite_eq_right (fun q => ((j _).mp q).2 (f.1 _ hm))]

theorem factor_essential (ad : AD M) (c : CountableIn M I)
    (s : Factor M I a Y F) (h : ∀ K, M.sub K F → Factor M I a Y K → K = F) :
    ∀ i, M.mem i F ↔ Positive M (extended M I) (changed M I a Y i) := by
  intro i
  constructor
  · intro hi no
    have e := h (erase M F i) (fun _ v => ((erase_spec _ _ _ _).mp v).1)
      (erase_null_change ad c s i no)
    exact ((erase_spec _ _ _ _).mp (show M.mem i (erase M F i) by rwa [e])).2 rfl
  obtain ⟨f,_,_,v⟩ := s
  exact factor_contains f.1 v

end IU223FO.Slice
