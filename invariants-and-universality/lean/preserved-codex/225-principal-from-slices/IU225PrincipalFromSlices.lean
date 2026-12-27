import IU225FixedMarkPalette
import IU225Transport

open IU16410 IU823FO Classical
noncomputable section
namespace IU225.BlockObservation
open IU225 IU225.AEToFull IU225.OrbitPairTest
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6900

theorem mark_mem {A : ListCode M} {a b : M.obj} {i j : N M} (hi : A.Pos i) :
    M.mem i.v (markSet A a b j) ↔ Mark a b i j := by
  rw [markSet_spec,asN_v,and_iff_right (native_site_mem A i hi)]

theorem aligned_marks {A : ListCode M} {a a' b : M.obj} {g : Fn M}
    (e : ∀ i, A.Pos i → get a i = get a' (g i)) {i j : N M} (hi : A.Pos i) :
    Mark a b i j ↔ Mark a' b (g i) j := by
  unfold Mark
  rw [e _ hi]

theorem fair_actual_point {P : Real M → Prop} (h : Full P) : ∃ r, P r := by
  obtain ⟨r,p,_⟩ := IU225.Avoid.lowerEscape h (0 : N M) (view M M.empty)
  exact ⟨r,p⟩

/-- For each original source permutation, transport the same fixed
    witness routing along exactly one target permutation. Whole-group
    simultaneous conull intersections are not used. -/
theorem equivariant_marks {A B : ListCode M} {F L a₀ b₀ : M.obj} (h₀ : StableMarks A B L a₀ b₀)
    (good : Full (fun r => ∀ a, Draw A r a →
      (∃ b, Rows B b ∧ read M F (orbitOf A a) = orbitOf B b) ∧
      ∀ b, Rows B b → read M F (orbitOf A a) = orbitOf B b → StableMarks A B L a b))
    {g : Fn M} (p : Perm A g) :
    ∃ h, Perm B h ∧ ∀ i j, A.Pos i → B.Pos j → Mark a₀ b₀ i j → Mark a₀ b₀ (g i) (h j) := by
  obtain ⟨r,pr,t,rt,pt⟩ := fair_actual_point (IU225.ReindexFull.full_pair_for_perm p good)
  obtain ⟨a,ha⟩ := draw_exists A r
  obtain ⟨a',ha'⟩ := draw_exists A t
  have eq (i : N M) (hi : A.Pos i) : get a i = get a' (g i) := by
    rw [ha.2 _ hi,ha'.2 _ (p.maps _ hi)]
    unfold sample
    rw [p.same _ hi,rt _ hi]
  have same := (show Align A a a' from ⟨g,p,eq⟩).eq
  obtain ⟨⟨b,hb,v⟩,st⟩ := pr a ha
  have w : read M F (orbitOf A a') = orbitOf B b := by rw [← same]; exact v
  have h := st b hb v
  have h' := (pt a' ha').2 b hb w
  obtain ⟨π,hπ,πeq⟩ := align_mark_palette h₀ h
  obtain ⟨ρ,hρ,ρeq⟩ := align_mark_palette h' h₀
  refine ⟨fun j => ρ (π j),hρ.comp hπ,?_⟩
  intro i j hi hj z
  have a₁ : Mark a b i (π j) :=
    (mark_mem hi).mp (πeq j hj ▸ (mark_mem hi).mpr z)
  have a₂ : Mark a' b (g i) (π j) := (aligned_marks eq hi).mp a₁
  have gi := p.maps _ hi
  exact (mark_mem gi).mp (ρeq _ (hπ.maps _ hj) ▸ (mark_mem gi).mpr a₂)

/-- An internally finite set of source addresses gives a genuinely
    coded finite bound on the corresponding numerical fiber. -/
theorem finite_address_small {S : M.obj} (fin : IU222FO.FiniteIn M S)
    {P : N M → Prop} (into : ∀ i, P i → M.mem i.v S) : Small P := by
  let n := IU222FO.card M S
  obtain ⟨e,h,inj⟩ := IU222FO.size_bijection (IU222FO.card_spec fin)
  let R := fun (i j : N M) => j < n ∧ read M e j.v = i.v
  obtain ⟨T,f⟩ := code (M := M) (f := fun i => pick 0 (R i))
    (by apply Num.pick; unfold R; fd)
  have props (i : N M) (hi : P i) : R i (val M T i) := by
    obtain ⟨j,hj,eq⟩ := (h i.v).mp (into _ hi)
    rw [f]
    change R i (pick (0 : N M) (R i))
    rw [pick_spec (p := R i) ⟨hj,eq⟩ (fun k hk => inj _ _ hk.1 hj (hk.2.trans eq.symm))]
    exact ⟨hj,eq⟩
  refine ⟨n,T,fun i hi => (props i hi).1,?_⟩
  intro i j hi hj eq
  exact N.ext ((props i hi).2.symm.trans (eq ▸ (props j hj).2))

def Used (A B : ListCode M) (a b : M.obj) (i : N M) :=
  A.Pos i ∧ ∃ j, B.Pos j ∧ Mark a b i j

theorem choose_match {A B : ListCode M} {F L a b : M.obj}
    (h : StableMarks A B L a b)
    (good : Full (fun r => ∀ a, Draw A r a →
      (∃ b, Rows B b ∧ read M F (orbitOf A a) = orbitOf B b) ∧
      ∀ b, Rows B b → read M F (orbitOf A a) = orbitOf B b → StableMarks A B L a b)) :
    ∃ U d, Match A B U d := by
  let U := collect M (Used A B a b)
  let R := fun i j => B.Pos j ∧ Mark a b i j
  have u (i : N M) : Has U i ↔ Used A B a b i := by
    apply collect_spec
    let i := Num.norm (V.root M)
    let j := Num.norm (V.last (base M))
    exact (posD A i).and (D.exN ((posD B j).and (markD (V.const _) (V.const _) i.up j)))
  have dR : D (base M).up (fun t => R (asN M t.1) (asN M t.2)) :=
    (posD B (Num.norm (V.last (base M)))).and
      (markD (V.const _) (V.const _) (Num.norm (V.root M)).up (Num.norm (V.last (base M))))
  obtain ⟨d,e⟩ := code (M := M) (f:=fun i => pick 0 (R i)) (Num.pick dR)
  have sel (i j : N M) (iA : A.Pos i) (p : R i j) : val M d i = j := by
    rw [e]
    exact pick_spec p fun k hk => by
      apply byContradiction
      intro ne
      exact h.geom.2.2 i k j iA hk.1 p.1 ne ⟨hk.2,p.2⟩
  have read_route (i : N M) (iU : Has U i) : A.Pos i ∧ R i (val M d i) := by
    obtain ⟨iA,j,jB,m⟩ := (u i).mp iU
    rw [sel i j iA ⟨jB,m⟩]
    exact ⟨iA,jB,m⟩
  have eqv (g : Fn M) (p : Perm A g) :
      ∃ k, Perm B k ∧ ∀ i, Has U i → Has U (g i) ∧ val M d (g i) = k (val M d i) := by
    obtain ⟨k,hk,w⟩ := equivariant_marks h good p
    refine ⟨k,hk,?_⟩
    intro i hi
    obtain ⟨iA,jB,m⟩ := read_route i hi
    have gx := p.maps _ iA
    have ky := hk.maps _ jB
    have z := w i (val M d i) iA jB m
    exact ⟨(u _).mpr ⟨gx,_,ky,z⟩,sel _ _ gx ⟨ky,z⟩⟩
  refine ⟨U,d,⟨fun i hi => (read_route i hi).1,?_,
    fun i hi => (read_route i hi).2.1,
    fun i hi => h.geom.2.1 i _ (read_route i hi).1 (read_route i hi).2.1 (read_route i hi).2.2,
    ?_,?_,?_⟩⟩
  · intro g p i hi
    obtain ⟨_,_,v⟩ := eqv g p
    exact (v i hi).1
  · intro j hj
    have jtab := h.table j hj
    rw [markTable_read A B a b hj] at jtab
    have non : ∃ i, M.mem i (markSet A a b j) := by
      apply byContradiction
      intro z
      exact jtab.2.1 (M.ext _ _ fun i =>
        ⟨fun hi => (z ⟨i,hi⟩).elim,fun v => (M.empty_spec _ v).elim⟩)
    obtain ⟨i,ij⟩ := non
    obtain ⟨pi,m⟩ := (markSet_spec A a b j i).mp ij
    have ni := (native_sites_spec A i).mp pi
    let j₀ : N M := ⟨i,ni.1⟩
    have jp : A.Pos j₀ := (asN_v j₀) ▸ ni.2
    have jm : Mark a b j₀ j := (asN_v j₀) ▸ m
    exact ⟨j₀,(u _).mpr ⟨jp,_,hj,jm⟩,sel _ _ jp ⟨hj,jm⟩⟩
  · intro j hj
    have jtab := h.table j hj
    rw [markTable_read A B a b hj] at jtab
    apply finite_address_small jtab.1.2
    rintro i ⟨iU,ij⟩
    obtain ⟨iA,_,m⟩ := read_route i iU
    exact (mark_mem iA).mpr (ij ▸ m)
  · intro g p
    obtain ⟨k,hk,v⟩ := eqv g p
    exact ⟨k,hk,fun i hi => (v i hi).2⟩

/-- The actual compact-target principal map is recovered on these
    concrete block lists from FiniteSlices, with no other law assumed. -/
theorem principal_from_finiteSlices (A B : ListCode M) (ad : AD M)
    (s : IU222FO.FiniteSlices M) : PrincipalExtraction A B := by
  intro F f push
  obtain ⟨L,good⟩ := stable_marks ad f push s
  obtain ⟨r,w⟩ := fair_actual_point good
  obtain ⟨a,ha⟩ := draw_exists A r
  obtain ⟨⟨b,hb,eb⟩,k⟩ := w a ha
  obtain ⟨U,d,m⟩ := choose_match (k b hb eb) good
  let K := collect M B.Pos
  have kspec (j : N M) : Has K j ↔ B.Pos j :=
    collect_spec (P := B.Pos) (posD B (Num.norm (V.root M))) j
  refine ⟨U,K,d,⟨m.sub,fun _ h => (kspec _).mp h,m.stable,
    fun i hi => (kspec _).mpr (m.maps i hi),m.legal,
    fun j hj => m.onto j ((kspec _).mp hj),fun j hj => m.finite j ((kspec _).mp hj),?_,?_⟩⟩
  · intro g hg
    obtain ⟨h,ph,eq⟩ := m.equiv g hg
    exact ⟨h,ph,fun j hj v => (v ((kspec _).mpr hj)).elim,eq⟩
  · refine ⟨M.empty,fun j hj u => (u ((kspec _).mpr hj)).elim,?_⟩
    exact good.mono fun r _ => ⟨id,perm_id B,fun _ _ => rfl,
      fun j hj u => (u ((kspec _).mpr hj)).elim⟩

theorem printed_numeric_of_finiteSlices (M : Model.{u})
    (s : AD M → IU222FO.FiniteSlices M) : PrintedNumeric M :=
  IU225.Shuffle.conditional M (fun ad A B => principal_from_finiteSlices A B ad (s ad))

theorem printed_weights_of_finiteSlices (M : Model.{u})
    (s : AD M → IU222FO.FiniteSlices M) : Printed225 M := by
  intro ad A B
  change RKImage A B ↔ ∃ w, Weights A B w
  exact (printed_numeric_of_finiteSlices M s ad A B).trans (numeric_iff A B).symm

end IU225.BlockObservation
