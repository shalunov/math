import IUS73Delete
/-! A full subset of the original degree-vector space, defined by
conditional agreement with a fresh complement. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

def patch (I E v w : M.obj) :=
  graphOn M I fun i => if M.mem i E then read M v i else read M w i

theorem patchV (I E : M.obj) {f g : Γ → M.obj} (u : V A f) (v : V A g) :
    V A fun t => patch I E (f t) (g t) :=
  vgraph (V.const _) (V.ite ((V.last A).mem (V.const E)) (u.up.rd (V.last A)) (v.up.rd (V.last A)))

theorem patch_read (I E v w i : M.obj) (u : M.mem i I) :
    read M (patch I E v w) i = if M.mem i E then read M v i else read M w i :=
  rd_graph (V.ite ((V.root M).mem (V.const E)) ((V.const v).rd (V.root M))
    ((V.const w).rd (V.root M))) u

theorem patch_maps {I v w : M.obj} (E : M.obj) (u : Maps M I (degrees M) v)
    (t : Maps M I (degrees M) w) : Maps M I (degrees M) (patch I E v w) := by
  apply maps_graph (V.ite ((V.root M).mem (V.const E)) ((V.const v).rd (V.root M))
    ((V.const w).rd (V.root M)))
  intro i h
  split
  · exact u.2 i h
  exact t.2 i h

theorem patch_eq (d : lists M I a) {E T : M.obj}
    (s : ∀ i : N M, M.mem i.v T ↔ ¬M.mem i.v E) (x y : Real M) :
    patch I E (vector M I a x) (vector M I a y) = vector M I a (mix (mask T) x y) := by
  apply maps_ext (patch_maps E (vector_maps _ _ _) (vector_maps _ _ _)) (vector_maps _ _ _)
  intro j l
  let i : N M := ⟨j,lists_sub d _ l⟩
  have e : asN M j = i := asN_v i
  rw [patch_read _ _ _ _ _ l,vector_get _ _ l,vector_get _ _ l,vector_get _ _ l,row_mix,e,s]
  change (if M.mem i.v E then _ else _) = _
  by_cases h : M.mem i.v E <;> simp [h]

def typical (I a H v : M.obj) :=
  Fair M (fun y => read M H v = read M H (patch I (essentials I a H) v (vector M I a y)))

theorem typicalD (I a H : M.obj) : D (base M) (typical I a H) := by
  apply fairD
  intro Δ B l t u w
  let v := (V.root M).pull u
  exact ((V.const H).rd v).eq ((V.const H).rd (patchV _ _ v (vectorV _ _ w)))

theorem supports (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b) : Supported I a H := by
  let E := essentials I a H
  obtain ⟨n,u⟩ := finite_head ad h
  have q (i : N M) : M.mem i.v (discarded E n n) ↔ ¬M.mem i.v E := by
    rw [disc_mem]
    exact ⟨fun t => t.elim (fun l p => nlt l (bounded_essentials ad u _ p)) And.right,
      fun t => (total n i).imp_right (fun l => ⟨l,t⟩)⟩
  let D₀ := IU881.cut M (vectors M I) (typical I a H)
  have r (v) : M.mem v D₀ ↔ M.mem v (vectors M I) ∧ typical I a H v :=
    mem_cut _ (typicalD _ _ _) _
  refine ⟨D₀,(mem_coins _ _ _).mpr ⟨fun _ t => ((r _).mp t).1,?_⟩,?_⟩
  · apply fair_mono (freeze ad (delete_rows ad d u n))
    intro x t
    apply (r _).mpr
    refine ⟨vector_in _ _ _,fair_mono t ?_⟩
    intro y p
    rw [patch_eq d q]
    exact p
  intro v w l m f
  obtain ⟨t,v₁⟩ := (r _).mp l
  obtain ⟨s,w₁⟩ := (r _).mp m
  obtain ⟨y,j,k⟩ := fair_nonempty (fair_both v₁ w₁)
  have e : patch I E v (vector M I a y) = patch I E w (vector M I a y) := by
    apply maps_ext (patch_maps E ((mem_vectors _ _).mp t) (vector_maps _ _ _))
      (patch_maps E ((mem_vectors _ _).mp s) (vector_maps _ _ _))
    intro i h
    rw [patch_read _ _ _ _ _ h,patch_read _ _ _ _ _ h]
    split
    next b => exact f i b
    rfl
  exact j.trans ((congrArg (read M H) e).trans k.symm)

theorem size (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b) :
    FiniteNonempty (M:=M) (essentials I a H) := by
  obtain ⟨i,l⟩ := nonempty_essential ad h (supports ad d h)
  obtain ⟨m,f,u,t,w⟩ := finite_essentials ad d h
  obtain ⟨j,v,_⟩ := w i l
  exact ⟨m,llt (zle _) v,f,u,t,w⟩

theorem factors (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b) :
    ∃ l : Listing M (essentials I a H), ∃ K, l.Factors I a H K := by
  obtain ⟨l⟩ := (listing_iff _).mp (size ad d h)
  exact ⟨l,l.restrict_support h (supports ad d h)⟩

end IU873Support
