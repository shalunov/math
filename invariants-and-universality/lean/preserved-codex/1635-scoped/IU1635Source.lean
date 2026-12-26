import IU1635Prefix
/-! Sh:175a 1.5. Decide the signs on the genuine proper prefix, pick a
fresh checked value in the station window and plant it in the first graph.
The later signed entries survive because the tests are downward closed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}

local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
namespace Script
variable (s : Script g)

theorem attach (h : ν.IsRegular) (p : g.Full) (i : T) (a : Atom)
    (ha : condition (prior i p) ≤ stageOneTest (g.head (Iio i)) (s.M i) a)
    (hb : ∀ b, b = a ∨ (i,b) ∈ p.val.2.entries →
      condition (prior i p) ≤ stageTwoTest (g.head (Iio i)) (s.R i) a b ∧
      condition (prior i p) ≤ stageTwoTest (g.head (Iio i)) (s.R i) b a) :
    ∃ q ≤ p, (i,a) ∈ q.val.2.entries := by
  let d : Data θ ν := ⟨p.val.2.graph, {(i,a)} ∪ p.val.2.entries,
    (mk_union_le _ _).trans_lt (add_lt_of_lt h.aleph0_le
      (by rw [mk_singleton]; exact one_lt_aleph0.trans_le h.aleph0_le) p.val.2.small)⟩
  have hd : d ≤ p.val.2 := ⟨le_rfl,subset_union_right⟩
  have hle (j : T) : (p.val.1,cut j d) ≤ (p.val.1,cut j p.val.2) := ⟨le_rfl,cut_mono j hd⟩
  have hl : g.Legal p.val.1 d := by
    intro j x hx
    rcases hx with hx|hx
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (j,x) = (i,a) from hx)
      refine ⟨(g.one _ _).lower (hle _) (((s.tests j (prior j p)).1 _).mpr ha),?_⟩
      intro b hmem
      have h' := hb b (hmem.imp_left fun he => (Prod.mk.inj (show (j,b) = (j,x) from he)).2)
      exact (g.two _ _ _).lower (hle _) (((s.tests j (prior j p)).2 _ _).mpr h'.1)
    · refine ⟨(g.one _ _).lower (hle _) (p.property.2 _ _ hx).1,?_⟩
      rintro b (hmem|hmem)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (j,b) = (i,a) from hmem)
        exact (g.two _ _ _).lower (hle _) (((s.tests j (prior j p)).2 _ _).mpr (hb x (Or.inr hx)).2)
      · exact (g.two _ _ _).lower (hle _) ((p.property.2 _ _ hx).2 _ hmem)
  exact ⟨insert _ _ hl,⟨le_rfl,hd⟩,Or.inl rfl⟩

theorem mapsBoth {i : T} {x y z w : V} (p : g.Before i) (he : x = y ↔ z = w)
    (hs : condition p ⊓ s.bit i x y = condition p ⊓ (g.head (Iio i)).edge z w) :
    condition p ≤ stageTwoTest (g.head (Iio i)) (s.R i) (.image x z) (.image y w) ∧
    condition p ≤ stageTwoTest (g.head (Iio i)) (s.R i) (.image y w) (.image x z) := by
  have sym (a b : V) : (g.head (Iio i)).edge a b ≤ (g.head (Iio i)).edge b a :=
    iSup_le fun q => (g.head (Iio i)).edge_pos q.val (((g.head _).read q.val).2.symmetric q.property)
  refine ⟨(stageTwoTest_maps ..).mpr ⟨he,hs⟩,(stageTwoTest_maps ..).mpr
    ⟨by rw [eq_comm (a := y),eq_comm (a := w)]; exact he,?_⟩⟩
  change condition p ⊓ s.bit i y x = _
  rw [show s.bit i y x = s.bit i x y from s.sym i y x,hs,(sym z w).antisymm (sym w z)]

set_option maxHeartbeats 1000000 in
include s in
theorem source (h : ν.IsRegular) (p : g.Full) (i : T) (x : V) :
    ∃ q ≤ p, ∃ z : V, (i,.image x z) ∈ q.val.2.entries := by
  classical
  by_cases has : ∃ z, (i,.image x z) ∈ p.val.2.entries
  · exact ⟨p,le_rfl,has⟩
  let D (a : p.val.2.entries) : PosetRO (g.Before i) := match a.val.2 with
    | .image y _ => s.bit i x y
    | .outside _ => ⊤
  obtain ⟨v,hv,hdec⟩ := meet_small_dense (before_closed g h i) p.val.2.small
    (fun a q => condition q ≤ D a ∨ condition q ≤ (D a)ᶜ)
    (fun a => IU1637.decide_below (D a)) (fun _ _ _ hq he =>
      he.imp ((condition_mono hq).trans) ((condition_mono hq).trans)) (prior i p)
  let S := range (fun a : p.val.2.entries => a.val.2.targetVertex)
  have hs : #S < ν := mk_range_le.trans_lt p.val.2.small
  let f := firstGraphEnsureVertices h S hs v.val.2.graph
  obtain ⟨q,hq,z,hxz,hz,hal⟩ := s.fresh_target h i x f.vertices f.small v.val.1
  let Sign (w : V) := ∃ y, (i,ExactAtom.image y w) ∈ p.val.2.entries ∧ condition v ≤ s.bit i x y
  let G := graphPlant h f z Sign
  let C := g.head (Iio i)
  obtain ⟨r,hr,he⟩ := C.lift v (q,G)
    ⟨hq,(graphPlant_stronger h f hz Sign).trans (firstGraphEnsureVertices_le h S hs _)⟩
  obtain ⟨u,hu,heu,hm⟩ := joinBefore h i p r (hr.trans hv)
  have hG : (C.read r).2 = G := congrArg Prod.snd he
  have hZ : z ∈ (C.read r).2.vertices := hG.symm ▸ (show z ∈ G.vertices from mem_insert _ _)
  have htarget {a : Atom} (ha : (i,a) ∈ p.val.2.entries) : a.targetVertex ∈ f.vertices :=
    Or.inr ⟨⟨(i,a),ha⟩,rfl⟩
  have hA : condition r ≤ stageOneTest C (s.M i) (.image x z) := by
    rw [stageOneTest,ite_eq_left hxz,C.prepPull_forces,he]
    exact hal
  suffices he' : ∃ t ≤ u, (i,.image x z) ∈ t.val.2.entries by
    obtain ⟨t,ht,hmem⟩ := he'
    exact ⟨t,ht.trans hu,z,hmem⟩
  apply s.attach h u i _ (by rw [heu]; exact hA)
  intro b hb
  rw [heu]
  rcases hb with rfl|hb
  · apply s.mapsBoth (x := x) (z := z) r (iff_of_true rfl rfl)
    have hloop := C.edge_pos r ((C.read r).2.reflexive hZ)
    rw [show s.bit i x x = ⊤ from s.refl i x,inf_top_eq,inf_eq_left.mpr hloop]
  have hb' := (hm _).mp hb
  cases b with
  | outside w =>
    have ne : z ≠ w := fun e => hz (e.symm ▸ (show w ∈ f.vertices from htarget hb'))
    rw [stageTwoTest,stageTwoTest,ite_eq_right ne,ite_eq_right ne.symm]
    exact ⟨le_top,le_top⟩
  | image y w =>
    have hfw : w ∈ f.vertices := htarget hb'
    have hne : z ≠ w := fun e => hz (e.symm ▸ hfw)
    have hxy : x ≠ y := fun e => has ⟨w,e.symm ▸ hb'⟩
    apply s.mapsBoth r (iff_of_false hxy hne)
    have hed : (C.read r).2.edge z w ↔ condition v ≤ s.bit i x y := by
      rw [hG,graphPlant_sign h f hz hfw]
      refine ⟨?_,fun h => ⟨y,hb',h⟩⟩
      rintro ⟨y',hy',hy⟩
      exact ((s.images (p := p) hy' hb').1.mpr rfl) ▸ hy
    have hd : condition v ≤ s.bit i x y ∨ condition v ≤ (s.bit i x y)ᶜ :=
      hdec ⟨(i,.image y w),hb'⟩
    rcases hd with hd|hd
    · exact (inf_eq_left.mpr ((condition_mono hr).trans hd)).trans
        (inf_eq_left.mpr (C.edge_pos r (hed.mpr hd))).symm
    · have hneg := C.edge_neg r hZ (show w ∈ (C.read r).2.vertices by
        rw [hG]; exact mem_insert_of_mem _ hfw)
        (fun he => no_bottom v ((le_inf (hed.mp he) hd).trans_eq inf_compl_eq_bot))
      exact (disjoint_iff.mp (le_compl_iff_disjoint_right.mp ((condition_mono hr).trans hd))).trans
        (disjoint_iff.mp (le_compl_iff_disjoint_right.mp hneg)).symm

end Script
end Gates
end IU1635
