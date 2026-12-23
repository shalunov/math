module
public import BlockUnfoldingExact
public import SparseInternalMetric

@[expose] public section
open scoped Cardinal
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.MenuNormalization
open OrdinaryBlocks InternalSparse InternalSparse.SparseConnector
open InternalSparse.SplitCompletion PacketTheorem
noncomputable section

structure Palette where
  allowed : (V : Type u) → SimpleGraph V → Prop
  invariant : ∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}, G ≃g H →
    (allowed V G ↔ allowed W H)
  bridges : ∀ {V : Type u} {K : SimpleGraph V}, Nonseparable K →
    Cardinal.mk K.support ≤ 2 → allowed _ (K.induce K.support)

variable {V W : Type u} (H : SimpleGraph W) (P : Palette.{u}) (m κ : Cardinal.{u})

def LegalBlock (K : SimpleGraph W) : Prop :=
  P.allowed _ (K.induce K.support) ∧
  (m < ℵ₀ → Cardinal.mk K.support ≤ m) ∧
  ∀ x ∈ K.support, Cardinal.mk K.support ≤ max m (valency H x) ∧
    (m < valency H x → valency K x < valency H x)

def Shape : Prop := ∀ K, IsMaximalBlock H K → LegalBlock H P m K

def admitted (b : Tag H) : Prop :=
  LegalBlock H P m (piece H b) ∧ ∀ x ∈ (piece H b).support, valency H x < κ

def retained : SimpleGraph W := ⨆ b : {b : Tag H // admitted H P m κ b}, piece H b.val

theorem retained_le : retained H P m κ ≤ H :=
  iSup_le (fun b => piece_le H b.val)

abbrev Old : Type u := {x : W // valency H x < κ}

abbrev Stub : Type u :=
  Σ x : Old H κ, {y : H.neighborSet x.val // ¬ (retained H P m κ).Adj x.val y.val}

abbrev Vertex : Type u := Old H κ ⊕ Stub H P m κ

theorem retained_strict {x y : W} (h : (retained H P m κ).Adj x y) :
    valency H y < κ := by
  obtain ⟨b,hb⟩ := iSup_adj.mp h
  exact b.property.2 y hb.right_mem_support

def cutAdj : Vertex H P m κ → Vertex H P m κ → Prop
  | .inl x,.inl y => (retained H P m κ).Adj x.val y.val
  | .inl x,.inr t | .inr t,.inl x => x = t.1
  | .inr _,.inr _ => False

def cutGraph : SimpleGraph (Vertex H P m κ) where
  Adj := cutAdj H P m κ
  symm.symm := by
    rintro (x|x) (y|y) h
    · exact h.symm
    · exact h
    · exact h
    · exact h
  loopless.irrefl := by
    rintro (x|x) h
    · exact h.ne rfl
    · exact h

def point (x : Old H κ) : Vertex H P m κ := .inl x

def project : cutGraph H P m κ →g H where
  toFun := Sum.elim Subtype.val (fun a => a.2.val.val)
  map_rel' := by
    rintro (x|x) (y|y) h
    · exact retained_le H P m κ h
    · change x = y.1 at h
      change H.Adj x.val y.2.val.val
      rw [h]
      exact y.2.val.property
    · change y = x.1 at h
      change H.Adj x.2.val.val y.val
      rw [h]
      exact x.2.val.property.symm
    · exact h.elim

theorem cutGraph_size (hκ : ℵ₀ ≤ κ) (hW : Cardinal.mk W ≤ κ) :
    Cardinal.mk (Vertex H P m κ) ≤ κ := by
  have hOld : Cardinal.mk (Old H κ) ≤ κ := (Cardinal.mk_subtype_le _).trans hW
  have hStub : Cardinal.mk (Stub H P m κ) ≤ κ := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_sum _ (fun _ => κ) (fun x =>
      (Cardinal.mk_subtype_le _).trans x.property.le)).trans
      (by
        rw [Cardinal.sum_const']
        exact (mul_le_mul' hOld le_rfl).trans_eq (Cardinal.mul_eq_self hκ))
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact Cardinal.add_le_of_le hκ hOld hStub

def oldStar (x : Old H κ) :
    (cutGraph H P m κ).neighborSet (point H P m κ x) ≃ H.neighborSet x.val := by
  classical
  let f (t : (cutGraph H P m κ).neighborSet (point H P m κ x)) : H.neighborSet x.val :=
    ⟨project H P m κ t.val,(project H P m κ).map_adj t.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨y,hy⟩ ⟨z,hz⟩ he
    apply Subtype.ext
    cases y with
    | inl y =>
      cases z with
      | inl z =>
        have he' : y.val = z.val := congrArg (fun r : H.neighborSet x.val => r.val) he
        exact congrArg Sum.inl (Subtype.ext he')
      | inr z =>
        change x = z.1 at hz
        change (retained H P m κ).Adj x.val y.val at hy
        subst x
        have he' : y.val = z.2.val.val := congrArg (fun r : H.neighborSet _ => r.val) he
        exact (z.2.property (he' ▸ hy)).elim
    | inr y =>
      cases z with
      | inl z =>
        change x = y.1 at hy
        change (retained H P m κ).Adj x.val z.val at hz
        subst x
        have he' : y.2.val.val = z.val := congrArg (fun r : H.neighborSet _ => r.val) he
        exact (y.2.property (he'.symm ▸ hz)).elim
      | inr z =>
        obtain ⟨a,y⟩ := y
        obtain ⟨b,z⟩ := z
        change x = a at hy
        change x = b at hz
        subst a
        subst b
        have he' : y.val.val = z.val.val := congrArg (fun r : H.neighborSet _ => r.val) he
        have h : y = z := Subtype.ext (Subtype.ext he')
        exact congrArg (fun w => Sum.inr (Sigma.mk x w)) h
  · intro y
    by_cases h : (retained H P m κ).Adj x.val y.val
    · let z : Old H κ := ⟨y.val,retained_strict H P m κ h⟩
      exact ⟨⟨.inl z,h⟩,Subtype.ext rfl⟩
    · exact ⟨⟨.inr ⟨x,⟨y,h⟩⟩,rfl⟩,Subtype.ext rfl⟩

theorem old_valency (x : Old H κ) :
    valency (cutGraph H P m κ) (point H P m κ x) = valency H x.val :=
  Cardinal.mk_congr (oldStar H P m κ x)

theorem stub_valency (t : Stub H P m κ) :
    valency (cutGraph H P m κ) (.inr t) = 1 := by
  have h : (cutGraph H P m κ).neighborSet (.inr t) = {Sum.inl t.1} := by
    ext x
    rcases x with (x|x)
    · change x = t.1 ↔ Sum.inl x = Sum.inl t.1
      exact ⟨congrArg Sum.inl,Sum.inl.inj⟩
    · change False ↔ Sum.inr x = Sum.inl t.1
      exact ⟨False.elim,fun hh => (Sum.inr_ne_inl hh).elim⟩
  rw [valency,h,Cardinal.mk_singleton]

theorem cutGraph_cap (hκ : ℵ₀ ≤ κ) (x : Vertex H P m κ) :
    valency (cutGraph H P m κ) x < κ := by
  rcases x with (x|x)
  · rw [show Sum.inl x = point H P m κ x from rfl,old_valency]
    exact x.property
  · rw [stub_valency]
    exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans_le hκ

theorem stub_bridge (t : Stub H P m κ) :
    (cutGraph H P m κ).IsBridge s(Sum.inr t, Sum.inl t.1) := by
  apply bridge_of_unique_cut (· = Sum.inr t) rfl Sum.inl_ne_inr
  intro x y h hx hy
  subst x
  cases y with
  | inl y =>
    change y = t.1 at h
    subst y
    rfl
  | inr y => exact h.elim

#print axioms old_valency
#print axioms stub_bridge

open InternalMetric

def oldIn : (retained H P m κ).induce (fun x => valency H x < κ) ↪g cutGraph H P m κ :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,Iff.rfl⟩

def oldProjection : Old H κ ↪ W := ⟨Subtype.val,Subtype.val_injective⟩

def liftBlock (K : SimpleGraph W) : SimpleGraph (Vertex H P m κ) :=
  (K.induce (fun x => valency H x < κ)).map (oldIn H P m κ).toEmbedding

theorem liftBlock_le (b : Tag H) (hb : admitted H P m κ b) :
    liftBlock H P m κ (piece H b) ≤ cutGraph H P m κ := by
  apply map_le_iff_le_comap.mpr
  exact fun _ _ he => iSup_adj.mpr ⟨⟨b,hb⟩,he⟩

theorem liftBlock_nonsep {K : SimpleGraph W} (hK : Nonseparable K)
    (hSup : K.support ⊆ (fun x => valency H x < κ)) :
    Nonseparable (liftBlock H P m κ K) :=
  nonseparable_map _ (nonseparable_induce_of_support_subset hSup hK)

theorem nontrivial_oldSupport {K : SimpleGraph (Vertex H P m κ)}
    (hK : IsMaximalBlock (cutGraph H P m κ) K)
    (hInf : Nontrivial K.edgeSet) : K.support ⊆ Set.range (oldIn H P m κ) := by
  obtain ⟨b,rfl⟩ := (maximal_iff_piece _ _).mp hK
  rintro (x|x) hx
  · exact ⟨x,rfl⟩
  · obtain ⟨y,hy⟩ := hx
    have hy' := piece_le (cutGraph H P m κ) b hy
    rcases y with (y|y)
    · change y = x.1 at hy'
      subst y
      exact (nontrivial_tag_no_bridge hInf _ hy (stub_bridge H P m κ x)).elim
    · exact hy'.elim

theorem oldSupport_or_small {K : SimpleGraph (Vertex H P m κ)}
    (hK : IsMaximalBlock (cutGraph H P m κ) K) :
    K.support ⊆ Set.range (oldIn H P m κ) ∨ Cardinal.mk K.support ≤ 2 := by
  classical
  by_cases h : Nontrivial K.edgeSet
  · exact Or.inl (nontrivial_oldSupport H P m κ hK h)
  · right
    obtain ⟨b,rfl⟩ := (maximal_iff_piece _ _).mp hK
    obtain ⟨a,c,ha,hTwo⟩ := (singleton_piece_data h).some
    have hsub : (piece (cutGraph H P m κ) b).support ⊆ {a,c} :=
      fun x hx => Set.mem_insert_iff.mpr ((hTwo x hx).imp_right Set.mem_singleton_iff.mpr)
    exact (Cardinal.mk_le_mk_of_subset hsub).trans
      (Cardinal.mk_insert_le.trans (by simp [one_add_one_eq_two]))

theorem retained_sup_the_original {K : SimpleGraph W} {x y : W}
    (hle : K ≤ retained H P m κ) (hNS : Nonseparable K) (hxy : K.Adj x y) :
    ∃ b : Tag H, admitted H P m κ b ∧ K ≤ piece H b := by
  obtain ⟨b,hb⟩ := iSup_adj.mp (hle hxy)
  let h : K ≤ H := hle.trans (retained_le H P m κ)
  have hg := nonseparable_le_piece H h hNS hxy
  have he : tag H ⟨s(x,y),h hxy⟩ = b.val := hb.choose_spec
  exact ⟨b.val,b.property,he ▸ hg⟩

theorem old_maximal_lift {K : SimpleGraph (Vertex H P m κ)}
    (hK : IsMaximalBlock (cutGraph H P m κ) K)
    (hOld : K.support ⊆ Set.range (oldIn H P m κ)) :
    ∃ b : Tag H, admitted H P m κ b ∧ K = liftBlock H P m κ (piece H b) := by
  let e := (oldIn H P m κ).toEmbedding
  let L := K.comap e
  let M := L.map (oldProjection H κ)
  have hL : Nonseparable L := nonseparable_comap_of_support_range e hOld hK.2.1
  have hM : Nonseparable M := nonseparable_map _ hL
  have hMR : M ≤ retained H P m κ := by
    apply map_le_iff_le_comap.mpr
    exact fun _ _ he => hK.1 he
  obtain ⟨x,y,hxy⟩ := hM.hasEdge
  obtain ⟨b,hb,hMle⟩ := retained_sup_the_original H P m κ hMR hM hxy
  have hKL : L.map e = K := map_eq_of_support_range e hOld
  have hle : K ≤ liftBlock H P m κ (piece H b) := by
    rw [← hKL]
    exact SimpleGraph.map_monotone e (map_le_iff_le_comap.mp hMle)
  exact ⟨b,hb,hle.antisymm (hK.2.2 _ (liftBlock_le H P m κ b hb) hle
    (liftBlock_nonsep H P m κ (piece_nonseparable H b) hb.2))⟩

theorem lift_maximal (b : Tag H) (hb : admitted H P m κ b) :
    IsMaximalBlock (cutGraph H P m κ) (liftBlock H P m κ (piece H b)) := by
  let L := liftBlock H P m κ (piece H b)
  have hL := liftBlock_nonsep H P m κ (piece_nonseparable H b) hb.2
  have hLG := liftBlock_le H P m κ b hb
  obtain ⟨p,q,hpq⟩ := hL.hasEdge
  let c := tag (cutGraph H P m κ) ⟨s(p,q),hLG hpq⟩
  let K := piece (cutGraph H P m κ) c
  have hK : IsMaximalBlock (cutGraph H P m κ) K := piece_maximal _ _
  have hLK : L ≤ K := nonseparable_le_piece _ hLG hL hpq
  have hEq : K = L := by
    by_cases hN : Nontrivial K.edgeSet
    · obtain ⟨d,hd,hKD⟩ := old_maximal_lift H P m κ hK
        (nontrivial_oldSupport H P m κ hK hN)
      have hOriginal : piece H b ≤ piece H d := by
        let f := (oldIn H P m κ).toEmbedding
        have hsub : (piece H b).induce (fun x => valency H x < κ) ≤
            (piece H d).induce (fun x => valency H x < κ) := by
          have hu : ((piece H b).induce (fun x => valency H x < κ)).map f ≤
              ((piece H d).induce (fun x => valency H x < κ)).map f := by
            change L ≤ liftBlock H P m κ (piece H d)
            rwa [← hKD]
          exact fun a b h => map_adj_apply.mp (hu (map_adj_apply.mpr h))
        intro x y hxy
        exact hsub (v := ⟨x,hb.2 x hxy.left_mem_support⟩) (w := ⟨y,hb.2 y hxy.right_mem_support⟩) hxy
      have hz := (piece_maximal H b).2.2 _ (piece_le H d) hOriginal (piece_nonseparable H d)
      exact hKD.trans (congrArg (liftBlock H P m κ) (hOriginal.antisymm hz).symm)
    · let _ : Subsingleton K.edgeSet := not_nontrivial_iff_subsingleton.mp hN
      apply hLK.antisymm' 
      intro x y hxy
      have he : s(x,y) = s(p,q) := congrArg Subtype.val
        (Subsingleton.elim (⟨s(x,y),hxy⟩ : K.edgeSet) ⟨s(p,q),hLK hpq⟩)
      exact (Sym2.eq_iff.mp he).elim
        (fun h => h.1.symm ▸ h.2.symm ▸ hpq)
        (fun h => h.1.symm ▸ h.2.symm ▸ hpq.symm)
  change IsMaximalBlock (cutGraph H P m κ) L
  rwa [← hEq]

#print axioms old_maximal_lift
#print axioms lift_maximal

theorem valency_mapped (K : SimpleGraph V) (f : V ↪ W) (x : V) :
    valency (K.map f) (f x) = valency K x := by
  let e : K ↪g K.map f := Embedding.map f K
  let p (y : K.neighborSet x) : (K.map f).neighborSet (f x) := e.mapNeighborSet x y
  apply (Cardinal.mk_congr (Equiv.ofBijective p ⟨(e.mapNeighborSet x).injective,?_⟩)).symm
  rintro ⟨y,hy⟩
  obtain ⟨a,b,he,ha,hb⟩ := (map_adj f _ _ _).mp hy
  have hxa : a = x := f.injective ha
  subst a
  exact ⟨⟨b,he⟩,Subtype.ext hb⟩

theorem legal_map_iff {U X : Type u} (A : SimpleGraph U) (B : SimpleGraph X)
    (K : SimpleGraph U) (f : U ↪ X)
    (hv : ∀ x ∈ K.support, valency B (f x) = valency A x) :
    LegalBlock B P m (K.map f) ↔ LegalBlock A P m K := by
  have hS := Cardinal.mk_congr (supportGraphMapIso K f).toEquiv
  have hP := P.invariant (supportGraphMapIso K f)
  unfold LegalBlock
  rw [← hP,← hS]
  constructor
  · rintro ⟨hP,hfin,h⟩
    refine ⟨hP,hfin,fun x hx => ?_⟩
    have hm : f x ∈ (K.map f).support := (support_map f K).symm ▸ ⟨x,hx,rfl⟩
    have hh := h (f x) hm
    rw [hv x hx,valency_mapped] at hh
    exact hh
  · rintro ⟨hP,hfin,h⟩
    refine ⟨hP,hfin,fun y hy => ?_⟩
    rw [SimpleGraph.support_map] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [hv x hx,valency_mapped]
    exact h x hx

theorem small_is_legal (hM : 2 ≤ m) {K : SimpleGraph W} (hK : Nonseparable K)
    (hu : Cardinal.mk K.support ≤ 2) :
    LegalBlock H P m K := by
  refine ⟨P.bridges hK hu,fun _ => hu.trans hM,fun x _ =>
    ⟨hu.trans (hM.trans (le_max_left _ _)),fun hh => ?_⟩⟩
  let e : K.neighborSet x ↪ K.support :=
    ⟨fun y => ⟨y.val,y.property.right_mem_support⟩,fun _ _ h =>
      Subtype.ext (congrArg (fun z : K.support => z.val) h)⟩
  exact ((Cardinal.mk_le_of_injective e.injective).trans hu).trans_lt (hM.trans_lt hh)

theorem normalized_shape (hM : 2 ≤ m) : Shape (cutGraph H P m κ) P m := by
  intro K hK
  rcases oldSupport_or_small H P m κ hK with hO|hSmall
  · obtain ⟨b,hb,rfl⟩ := old_maximal_lift H P m κ hK hO
    let f := (oldIn H P m κ).toEmbedding
    let i := oldProjection H κ
    let L := (piece H b).induce (fun x => valency H x < κ)
    have hm : L.map i = piece H b := map_eq_of_support_range i (fun x hx => ⟨⟨x,hb.2 x hx⟩,rfl⟩)
    have hmP := (P.invariant (supportGraphMapIso L i))
    have hP : P.allowed _ (L.induce L.support) := hmP.mpr (hm.symm ▸ hb.1.1)
    have him : Cardinal.mk L.support = Cardinal.mk (piece H b).support :=
      (Cardinal.mk_congr (supportGraphMapIso L i).toEquiv).trans (congrArg (fun K : SimpleGraph W => Cardinal.mk K.support) hm)
    have hlift (x : Old H κ) : valency (L.map f) (f x) = valency (piece H b) x.val := by
      rw [valency_mapped,← hm]
      exact (valency_mapped L i x).symm
    have hrank : Cardinal.mk (L.map f).support = Cardinal.mk (piece H b).support :=
      (Cardinal.mk_congr (supportGraphMapIso L f).toEquiv).symm.trans him
    refine ⟨(P.invariant (supportGraphMapIso L f)).mp hP,fun h => hrank.trans_le (hb.1.2.1 h),?_⟩
    intro u hu
    change u ∈ (L.map f).support at hu
    rw [SimpleGraph.support_map] at hu
    obtain ⟨x,hx,rfl⟩ := hu
    have hx' : x.val ∈ (piece H b).support := (piece H b).support_induce_subset_coe_preimage_support _ hx
    let t := valency (cutGraph H P m κ) (point H P m κ x)
    change Cardinal.mk (L.map f).support ≤ max m t ∧
      (m < t → valency (L.map f) (f x) < t)
    dsimp only [t]
    rw [hrank,old_valency,hlift]
    exact hb.1.2.2 x.val hx'
  · exact small_is_legal (cutGraph H P m κ) P m hM hK.2.1 hSmall

def MenuEmb (G : SimpleGraph V) (F : SimpleGraph W) (m : Cardinal.{u}) : Prop :=
  ∃ e : G ↪g F, PreservesEDist G F e ∧ PreservesValency G F e ∧
    (∀ x, valency G x ≤ m → FillsStar G F e x) ∧
    ∀ K, IsMaximalBlock G K → IsMaximalBlock F (K.map e.toEmbedding)

theorem normalization_keeps_embedding {G : SimpleGraph V}
    (hG : Shape G P m) (hCap : ∀ x, valency G x < κ)
    (he : MenuEmb G H m) : MenuEmb G (cutGraph H P m κ) m := by
  obtain ⟨e,hD,hV,hStar,hB⟩ := he
  let f (x : V) : Old H κ := ⟨e x,(hV x).symm.trans_lt (hCap x)⟩
  have hAdmit {K : SimpleGraph V} (hK : IsMaximalBlock G K) :
      ∃ b : Tag H, admitted H P m κ b ∧ K.map e.toEmbedding = piece H b := by
    obtain ⟨b,hb⟩ := (maximal_iff_piece H _).mp (hB K hK)
    refine ⟨b,⟨?_,?_⟩,hb⟩
    · rw [← hb]
      exact (legal_map_iff P m G H K e.toEmbedding (fun x _ => (hV x).symm)).mpr (hG K hK)
    · intro x hx
      rw [← hb,SimpleGraph.support_map] at hx
      obtain ⟨y,_,rfl⟩ := hx
      exact (f y).property
  have hAdj {x y : V} (h : G.Adj x y) : (retained H P m κ).Adj (e x) (e y) := by
    let c := tag G ⟨s(x,y),h⟩
    let K := piece G c
    obtain ⟨b,hb,hcode⟩ := hAdmit (piece_maximal G c)
    have hxy : K.Adj x y := ⟨h,rfl⟩
    have hmap : (K.map e.toEmbedding).Adj (e x) (e y) := map_adj_apply.mpr hxy
    rw [hcode] at hmap
    exact iSup_adj.mpr ⟨⟨b,hb⟩,hmap⟩
  let g : G ↪g cutGraph H P m κ :=
    ⟨⟨fun x => .inl (f x),fun _ _ hh => e.injective
      (congrArg Subtype.val (Sum.inl.inj hh))⟩,fun {x y} => by
        change (retained H P m κ).Adj (e x) (e y) ↔ G.Adj x y
        exact ⟨fun h => e.map_adj_iff.mp (retained_le H P m κ h),hAdj⟩⟩
  refine ⟨g,?_,fun x => (hV x).trans (old_valency H P m κ (f x)).symm,?_,?_⟩
  · intro x y
    have h := edist_le_of_hom (project H P m κ) (g x) (g y)
    change H.edist (e x) (e y) ≤ (cutGraph H P m κ).edist (g x) (g y) at h
    exact (edist_le_of_hom g.toHom x y).antisymm ((hD x y).symm.trans_le h)
  · intro x hx
    apply Set.Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact g.toHom.map_adj hy
    · intro z hz
      have hz' : H.Adj (e x) (project H P m κ z) := (project H P m κ).map_adj hz
      change project H P m κ z ∈ H.neighborSet (e x) at hz'
      rw [← hStar x hx] at hz'
      obtain ⟨y,hy,hyz⟩ := hz'
      have hf : g y = z := by
        let b : (cutGraph H P m κ).neighborSet (point H P m κ (f x)) := ⟨g y,g.toHom.map_adj hy⟩
        let c : (cutGraph H P m κ).neighborSet (point H P m κ (f x)) := ⟨z,hz⟩
        have heq : oldStar H P m κ (f x) b = oldStar H P m κ (f x) c :=
          Subtype.ext hyz
        exact congrArg Subtype.val ((oldStar H P m κ (f x)).injective heq)
      exact ⟨y,hy,hf⟩
  · intro K hK
    obtain ⟨b,hb,hcode⟩ := hAdmit hK
    have hh : liftBlock H P m κ (K.map e.toEmbedding) = K.map g.toEmbedding := by
      ext x y
      unfold liftBlock
      rw [map_adj,map_adj]
      constructor
      · rintro ⟨a,b,hab,rfl,rfl⟩
        obtain ⟨s,t,he,hs,ht⟩ := (map_adj e.toEmbedding _ _ _).mp hab
        exact ⟨s,t,he,congrArg Sum.inl (Subtype.ext hs),congrArg Sum.inl (Subtype.ext ht)⟩
      · rintro ⟨s,t,he,rfl,rfl⟩
        exact ⟨f s,f t,map_adj_apply.mpr he,rfl,rfl⟩
    rw [← hh,hcode]
    exact lift_maximal H P m κ b hb

#print axioms normalized_shape
#print axioms normalization_keeps_embedding

theorem shape_iso {U X : Type u} {A : SimpleGraph U} {B : SimpleGraph X}
    (e : A ≃g B) (hA : Shape A P m) : Shape B P m := by
  intro K hK
  let L := K.map e.symm.toEquiv.toEmbedding
  have hL : IsMaximalBlock A L := iso_map_max e.symm hK
  have hInv : L.map e.toEquiv.toEmbedding = K := by
    change (K.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = K
    rw [iso_map_eq_comap e.symm]
    exact map_eq_of_support_range e.toEquiv.toEmbedding (fun x _ => ⟨e.symm x,e.apply_symm_apply x⟩)
  rw [← hInv]
  exact (legal_map_iff P m A B L e.toEquiv.toEmbedding
    (fun x _ => (valency_iso e x).symm)).mpr (hA L hL)

theorem menuEmb_target_iso {U X : Type u} {A : SimpleGraph U} {B : SimpleGraph X}
    {G : SimpleGraph V} (e : A ≃g B) (h : MenuEmb G A m) : MenuEmb G B m := by
  obtain ⟨f,hd,hv,hs,hb⟩ := h
  let g := e.toEmbedding.comp f
  refine ⟨g,fun x y => (preservesEDist_of_iso e (f x) (f y)).trans (hd x y),
    fun x => (hv x).trans (valency_iso e (f x)),?_,?_⟩
  · intro x hx
    change ((fun y => e (f y)) '' G.neighborSet x) = B.neighborSet (e (f x))
    rw [show ((fun y => e (f y)) '' G.neighborSet x) =
      e '' (f '' G.neighborSet x) by simp only [Set.image_image]]
    rw [hs x hx,iso_whole_star e _]
  · intro K hK
    have h := iso_map_max e (hb K hK)
    rw [map_comp_eq] at h
    exact h

abbrev Guest (P : Palette.{u}) (m κ : Cardinal.{u}) :=
  {G : CappedGraph κ // Shape G.val.graph P m}

def MenuInternalCover (P : Palette.{u}) (m κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G F : Guest P m κ) => MenuEmb G.val.val.graph F.val.val.graph m) q

def MenuArbitraryCover (P : Palette.{u}) (m κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : Guest P m κ) (F : GraphCode κ) => MenuEmb G.val.val.graph F.graph m) q

def normalize (hκ : ℵ₀ ≤ κ) (hm : 2 ≤ m) (H : GraphCode κ) : Guest P m κ := by
  let Y := cutGraph H.graph P m κ
  have hsize := cutGraph_size H.graph P m κ hκ H.cardVertsLe
  let c := GraphCode.ofGraph Y hsize
  let e := GraphCode.normalIso Y hsize
  exact ⟨⟨c,fun x => (valency_iso e.symm x).trans_lt (cutGraph_cap H.graph P m κ hκ (e.symm x))⟩,
    shape_iso P m e (normalized_shape H.graph P m κ hm)⟩

/-- Arbitrary graph receivers and internal palette receivers give the
same budgets; no packet-product arithmetic enters this reduction. All
old retained stars keep their cardinalities, even away from the image. -/
theorem menu_arbitrary_iff_internal (hκ : ℵ₀ ≤ κ) (hm : 2 ≤ m) (q : Cardinal.{u}) :
    MenuArbitraryCover P m κ q ↔ MenuInternalCover P m κ q := by
  constructor
  · intro h
    refine cofinalAt_of_coding id (normalize P m κ hκ hm) ?_ q h
    intro G H he
    exact menuEmb_target_iso m
      (GraphCode.normalIso (cutGraph H.graph P m κ)
        (cutGraph_size H.graph P m κ hκ H.cardVertsLe))
      (normalization_keeps_embedding H.graph P m κ G.property G.val.property he)
  · intro h
    exact cofinalAt_of_coding id (fun F : Guest P m κ => F.val.val) (fun _ _ h => h) q h

#print axioms menu_arbitrary_iff_internal

end
end IU.Root.BlockIncidence.MenuNormalization
