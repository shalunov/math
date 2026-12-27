import IUS73Factor
/-! Freeze exactly the other coordinates, obtaining an internal map on
the entire degree carrier. No fibre-dependent choice of lifts is made. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

def plug (I v : M.obj) (i : N M) (B : M.obj) :=
  graphOn M I fun j => if i.v = j then B else read M v j

theorem plugV (I : M.obj) {f g : Γ → M.obj} (u : V A f) (n : Num A i) (v : V A g) :
    V A fun t => plug I (f t) (i t) (g t) :=
  vgraph (V.const _) (V.ite (n.up.v.eq (V.last A)) v.up (u.up.rd (V.last A)))

theorem plug_maps {I v B : M.obj} (i : N M) (u : Maps M I (degrees M) v)
    (t : M.mem B (degrees M)) : Maps M I (degrees M) (plug I v i B) := by
  apply maps_graph (V.ite ((V.const i.v).eq (V.root M)) (V.const B) ((V.const v).rd (V.root M)))
  intro j h
  split
  · exact t
  exact u.2 j h

def frozen (I a H : M.obj) (i : N M) (x : Real M) :=
  graphOn M (degrees M) fun B => read M H (plug I (vector M I a x) i B)

theorem frozenV (I a H : M.obj) (n : Num A i) (v : RV A x) :
    V A fun t => frozen I a H (i t) (x t) :=
  vgraph (V.const _) ((V.const H).rd (plugV I (vectorV I a v.up) n.up (V.last A)))

theorem frozen_maps (h : ImageLaw I a H b) (i : N M) (x : Real M) :
    Maps M (degrees M) (degrees M) (frozen I a H i x) :=
  maps_graph ((V.const H).rd (plugV I (V.const _) (Num.const _) (V.root M)))
    (fun _ t => h.1.2 _ ((mem_vectors _ _).mpr (plug_maps _ (vector_maps _ _ _) t)))

def draw (K : M.obj) (c y : Real M) := read M K (degree (join c y))

theorem drawV {f : Γ → M.obj} (v : V A f) (t : RV A x) (u : RV A y) :
    V A fun r => draw (f r) (x r) (y r) :=
  v.rd (V.degree (joinV t u))

theorem draw_eq (d : lists M I a) (H : M.obj) (i : N M) (x y : Real M) :
    draw (frozen I a H i x) (param a i) y = output I a H (resample i x y) := by
  rw [draw,frozen,rd_graph ((V.const H).rd (plugV I (V.const _) (Num.const _) (V.root M)))
    (in_degrees _)]
  apply congrArg (read M H)
  apply maps_ext (plug_maps _ (vector_maps _ _ _) (in_degrees _)) (vector_maps _ _ _)
  intro j t
  let k : N M := ⟨j,lists_sub d _ t⟩
  rw [plug,rd_graph (V.ite ((V.const i.v).eq (V.root M)) (V.const _)
    ((V.const _).rd (V.root M))) t,resample_coordinate a i x y (i:=k) t]
  by_cases e : i = k
  · subst i; rw [ite_eq_left rfl,ite_eq_left rfl];rfl
  rw [ite_eq_right (fun q => e (N.ext q)),ite_eq_right e]

theorem same_draw (d : lists M I a) (H : M.obj) (i : N M) (x z y : Real M) :
    draw (frozen I a H i (resample i x z)) (param a i) y =
      draw (frozen I a H i x) (param a i) y := by
  rw [draw_eq d,draw_eq d]
  apply same_rows
  intro j
  by_cases v : i = j
  · subst j; rw [resample_same,resample_same]
  rw [resample_other v,resample_other v,resample_other v]

theorem changed (ad : AD M) (d : lists M I a) {i : N M}
    (e : M.mem i.v (essentials I a H)) :
    Fair M fun x => Fair M fun y => output I a H x ≠ draw (frozen I a H i x) (param a i) y := by
  have u : TailStable (Unchanged I a H i) := by
    intro x y h r
    obtain ⟨n,l⟩ := sample_same (evenSlots M) h
    obtain ⟨m,w⟩ := sample_same (oddSlots M) h
    have q : vector M I a (resample i (arrayTape x) (freshTape x)) =
        vector M I a (resample i (arrayTape y) (freshTape y)) := by
      apply maps_ext (vector_maps _ _ _) (vector_maps _ _ _)
      intro j t
      let k : N M := ⟨j,lists_sub d _ t⟩
      rw [resample_coordinate a i _ _ (i:=k) t,resample_coordinate a i _ _ (i:=k) t,
        vector_stable I a (arrayTape x) (arrayTape y) n l]
      split
      · exact joined_equal _ _ _ m w
      rfl
    unfold Unchanged output at r ⊢
    rwa [← vector_stable I a (arrayTape x) (arrayTape y) n l,← q]
  have g := (zero_one ad (P:=Unchanged I a H i)
    (fun z => unchangedD _ _ _ (Num.const _) z) u).resolve_left
    (((mem_essentials _ _ _ _).mp e).2)
  have t := sections ad (P:=fun z => ¬Unchanged I a H i z)
    (fun z => (unchangedD _ _ _ (Num.const _) z).neg) g
  simpa only [Unchanged,(split_join _ _).1,(split_join _ _).2,draw_eq d,Ne] using t

theorem fresh_sections (ad : AD M) (i : N M) {P : Real M → Prop}
    (d : Region M P) (h : Fair M P) :
    Fair M fun x => Fair M fun y => P (resample i x y) := by
  have v := sections ad (P:=fun t => P (resample i (arrayTape t) (freshTape t)))
    (fun z => d ((rowSlots i).insertV ((oddSlots M).sampleV z) ((evenSlots M).sampleV z)))
    (resampled_fair i h)
  simpa only [(split_join _ _).1,(split_join _ _).2] using v

def Atomless (K : M.obj) (c : Real M) :=
  ∀ B, Fair M (fun y => draw K c y ≠ B)

theorem active_atomless (ad : AD M) (d : lists M I a) {i : N M}
    (e : M.mem i.v (essentials I a H)) :
    Fair M fun x => Atomless (frozen I a H i x) (param a i) := by
  let P := fun x => Fair M fun y => output I a H x ≠ draw (frozen I a H i x) (param a i) y
  have t : Region M P := by
    intro Δ B x v
    apply fairD
    intro Δ₁ B₁ l y u w
    let p := v.pull u
    exact ((outD _ _ _ p).eq (drawV (frozenV _ _ _ (Num.const _) p) (RV.const _) w)).neg
  apply fair_mono (fresh_sections ad i t (changed ad d e))
  intro x r B
  by_cases p : ∃ y, draw (frozen I a H i x) (param a i) y = B ∧ P (resample i x y)
  · obtain ⟨y,l,m⟩ := p
    apply fair_mono m
    intro z u q
    apply u
    rw [same_draw d,← draw_eq d,l,q]
  exact fair_mono r (fun y h u => p ⟨y,u,h⟩)
end IU873Support
