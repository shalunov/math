module
public import InvariantsAndUniversality.Universality.RootValency.RootDecoder

@[expose] public section
open scoped Cardinal
universe u

namespace IU.Root.TwoPosition.ColorAmalgamation
noncomputable section

structure Colored (Γ : Type u) where
  verts : Type u
  graph : SimpleGraph verts
  label : verts → Cardinal.{u}
  color : verts → Γ

namespace Colored
variable {Γ : Type u}

def Bound (G : Colored Γ) (κ : Cardinal.{u}) :=
  ∀ x, valency G.graph x ≤ G.label x ∧ G.label x < κ

def Fits (G : Colored Γ) (κ t : Cardinal.{u}) (b : Γ → Cardinal.{u}) :=
  Cardinal.mk G.verts ≤ t ∧ G.Bound κ ∧ ∀ γ, Cardinal.mk {x : G.verts // G.color x = γ} ≤ b γ

structure Emb (G H : Colored Γ) where
  graph : G.graph ↪g H.graph
  label : ∀ x, H.label (graph x) = G.label x
  color : ∀ x, H.color (graph x) = G.color x

def Emb.comp {A B C : Colored Γ} (g : Emb B C) (f : Emb A B) : Emb A C :=
  ⟨g.graph.comp f.graph,fun x => (g.label (f.graph x)).trans (f.label x),
    fun x => (g.color (f.graph x)).trans (f.color x)⟩

def restrict (G : Colored Γ) (S : Set G.verts) : Colored Γ :=
  ⟨S,G.graph.comap Subtype.val,G.label ∘ Subtype.val,G.color ∘ Subtype.val⟩

def restrictEmb (G : Colored Γ) (S : Set G.verts) : (G.restrict S).Emb G :=
  ⟨SimpleGraph.Embedding.comap ⟨Subtype.val,Subtype.val_injective⟩ G.graph,fun _ => rfl,fun _ => rfl⟩

theorem restrictFits (G : Colored Γ) (S : Set G.verts) {κ t s : Cardinal.{u}}
    {b : Γ → Cardinal.{u}} (hG : G.Fits κ s b) (hS : Cardinal.mk S ≤ t) :
    (G.restrict S).Fits κ t (fun γ => min t (b γ)) := by
  refine ⟨hS,?_,fun γ => le_min ((Cardinal.mk_subtype_le _).trans hS) ?_⟩
  · intro x
    exact ⟨(Cardinal.mk_le_of_injective ((G.restrictEmb S).graph.mapNeighborSet x).injective).trans
      (hG.2.1 x.val).1,(hG.2.1 x.val).2⟩
  · exact (Cardinal.mk_le_of_injective (f := fun x : {x : S // (G.restrict S).color x = γ} =>
      (⟨x.val.val,x.property⟩ : {x : G.verts // G.color x = γ}))
      (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : {x : G.verts // G.color x = γ} => z.val) h)))).trans (hG.2.2 γ)

def seed (G : Colored Γ) (b : Γ → Cardinal.{u}) (ρ : Cardinal.{u}) : Set G.verts :=
  {x | b (G.color x) ≤ ρ}

def stage (G : Colored Γ) (b : Γ → Cardinal.{u}) (ρ : Cardinal.{u}) : ℕ → Set G.verts
  | 0 => G.seed b ρ
  | n+1 => G.stage b ρ n ∪ ⋃ x : {x : G.stage b ρ n // G.label x.val ≤ ρ}, G.graph.neighborSet x.val.val

def lowCut (G : Colored Γ) (b : Γ → Cardinal.{u}) (ρ : Cardinal.{u}) : Set G.verts :=
  ⋃ n : ℕ, G.stage b ρ n

theorem seed_mem_cut (G : Colored Γ) {b : Γ → Cardinal.{u}} {ρ : Cardinal.{u}} {x : G.verts}
    (hx : b (G.color x) ≤ ρ) : x ∈ G.lowCut b ρ :=
  Set.mem_iUnion.mpr ⟨0,hx⟩

theorem cut_closed (G : Colored Γ) {b : Γ → Cardinal.{u}} {ρ : Cardinal.{u}} {x y : G.verts}
    (hx : x ∈ G.lowCut b ρ) (hd : G.label x ≤ ρ) (ha : G.graph.Adj x y) : y ∈ G.lowCut b ρ := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨n+1,Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨x,hn⟩,hd⟩,ha⟩)⟩

private theorem seed_card (G : Colored Γ) {κ t ρ : Cardinal.{u}} {b : Γ → Cardinal.{u}}
    (hG : G.Fits κ t b) (hρ : ℵ₀ ≤ ρ) (hΓ : Cardinal.mk Γ ≤ ρ) : Cardinal.mk (G.seed b ρ) ≤ ρ := by
  let T (γ : {γ : Γ // b γ ≤ ρ}) := {x : G.verts // G.color x = γ.val}
  let f (x : G.seed b ρ) : Sigma T := ⟨⟨G.color x.val,x.property⟩,⟨x.val,rfl⟩⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun y : Sigma T => y.2.val) h)
  have hsum : Cardinal.mk (Sigma T) ≤ ρ := by
    rw [Cardinal.mk_sigma]
    exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul'
      ((Cardinal.mk_subtype_le _).trans hΓ)
      (ciSup_le' fun γ : {γ : Γ // b γ ≤ ρ} => (hG.2.2 γ.val).trans γ.property))).trans_eq
      (Cardinal.mul_eq_self hρ)
  exact (Cardinal.mk_le_of_injective hf).trans hsum

theorem cut_card (G : Colored Γ) {κ t ρ : Cardinal.{u}} {b : Γ → Cardinal.{u}}
    (hG : G.Fits κ t b) (hρ : ℵ₀ ≤ ρ) (hΓ : Cardinal.mk Γ ≤ ρ) : Cardinal.mk (G.lowCut b ρ) ≤ ρ := by
  have hs : ∀ n, Cardinal.mk (G.stage b ρ n) ≤ ρ := by
    intro n
    induction n with
    | zero => exact seed_card G hG hρ hΓ
    | succ n ih =>
      have hUnion : Cardinal.mk (⋃ x : {x : G.stage b ρ n // G.label x.val ≤ ρ},
          G.graph.neighborSet x.val.val) ≤ ρ := by
        exact ((Cardinal.mk_iUnion_le _).trans (mul_le_mul'
          ((Cardinal.mk_subtype_le _).trans ih) (ciSup_le' fun x : {x : G.stage b ρ n // G.label x.val ≤ ρ} => (hG.2.1 x.val.val).1.trans x.property))).trans_eq
          (Cardinal.mul_eq_self hρ)
      exact (Cardinal.mk_union_le _ _).trans ((add_le_add ih hUnion).trans_eq (Cardinal.add_eq_self hρ))
  have hE : G.lowCut b ρ = ⋃ n : ULift.{u} ℕ, G.stage b ρ n.down := by
    ext x
    exact ⟨fun h => by obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h; exact Set.mem_iUnion.mpr ⟨ULift.up n,hn⟩,
      fun h => by obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h; exact Set.mem_iUnion.mpr ⟨n.down,hn⟩⟩
  rw [hE]
  exact ((Cardinal.mk_iUnion_le _).trans (mul_le_mul' (by simpa using hρ)
    (ciSup_le' fun n : ULift.{u} ℕ => hs n.down))).trans_eq (Cardinal.mul_eq_self hρ)

section Glue
variable {I : Type u} (B : Colored Γ) (G : I → Colored Γ)
  (S : ∀ i, Set (G i).verts) (e : ∀ i, ((G i).restrict (S i)).Emb B)

abbrev Fresh (i : I) := {x : (G i).verts // x ∉ S i}

abbrev Vertex := B.verts ⊕ (Σ i, Fresh G S i)

def place (i : I) (x : (G i).verts) : Vertex B G S := by
  classical
  exact if h : x ∈ S i then .inl ((e i).graph ⟨x,h⟩) else .inr ⟨i,⟨x,h⟩⟩

@[simp] theorem place_old (i : I) (x : S i) :
    place B G S e i x.val = .inl ((e i).graph x) := by simp [place,x.property]

@[simp] theorem place_new (i : I) (x : Fresh G S i) :
    place B G S e i x.val = .inr ⟨i,x⟩ := by simp [place,x.property]

theorem place_eq_left (i : I) (x : (G i).verts) {v : B.verts}
    (h : place B G S e i x = .inl v) : ∃ hx : x ∈ S i, (e i).graph ⟨x,hx⟩ = v := by
  by_cases hx : x ∈ S i
  · exact ⟨hx,Sum.inl.inj ((place_old B G S e i ⟨x,hx⟩).symm.trans h)⟩
  · exact (Sum.inr_ne_inl ((place_new B G S e i ⟨x,hx⟩).symm.trans h)).elim

theorem place_eq_right (i : I) (x : (G i).verts) {p : Σ j, Fresh G S j}
    (h : place B G S e i x = .inr p) : ∃ hx : x ∉ S i, (⟨i,⟨x,hx⟩⟩ : Σ j, Fresh G S j) = p := by
  by_cases hx : x ∈ S i
  · exact (Sum.inl_ne_inr ((place_old B G S e i ⟨x,hx⟩).symm.trans h)).elim
  · exact ⟨hx,Sum.inr.inj ((place_new B G S e i ⟨x,hx⟩).symm.trans h)⟩

def placeInj (i : I) : (G i).verts ↪ Vertex B G S := by
  refine ⟨place B G S e i,?_⟩
  intro x y h
  change place B G S e i x = place B G S e i y at h
  by_cases hx : x ∈ S i
  · have hx' := place_old B G S e i ⟨x,hx⟩
    obtain ⟨hy,hh⟩ := place_eq_left B G S e i y (h.symm.trans hx')
    exact congrArg Subtype.val ((e i).graph.injective hh.symm)
  · have hx' := place_new B G S e i ⟨x,hx⟩
    obtain ⟨hy,hh⟩ := place_eq_right B G S e i y (h.symm.trans hx')
    exact congrArg Subtype.val (heq_iff_eq.mp (Sigma.mk.inj_iff.mp hh).2).symm

def gluedGraph : SimpleGraph (Vertex B G S) :=
  B.graph.map (⟨Sum.inl,Sum.inl_injective⟩ : B.verts ↪ Vertex B G S) ⊔ ⨆ i, (G i).graph.map (placeInj B G S e i)

theorem glued_left (v w : B.verts) :
    (gluedGraph B G S e).Adj (.inl v) (.inl w) ↔ B.graph.Adj v w := by
  simp only [gluedGraph,SimpleGraph.sup_adj,SimpleGraph.iSup_adj,SimpleGraph.map_adj]
  constructor
  · rintro (⟨x,y,h,hx,hy⟩ | ⟨i,x,y,h,hx,hy⟩)
    · simpa [Sum.inl.inj hx,Sum.inl.inj hy] using h
    · obtain ⟨hx',he₁⟩ := place_eq_left B G S e i x hx
      obtain ⟨hy',he₂⟩ := place_eq_left B G S e i y hy
      simpa [← he₁,← he₂] using (e i).graph.toHom.map_adj
        (show ((G i).restrict (S i)).graph.Adj ⟨x,hx'⟩ ⟨y,hy'⟩ from h)
  · intro h
    exact Or.inl ⟨v,w,h,rfl,rfl⟩

theorem glued_incident_new (i : I) (x : Fresh G S i) (v : Vertex B G S) :
    (gluedGraph B G S e).Adj (.inr ⟨i,x⟩) v ↔
      ∃ y, place B G S e i y = v ∧ (G i).graph.Adj x.val y := by
  simp only [gluedGraph,SimpleGraph.sup_adj,SimpleGraph.iSup_adj,SimpleGraph.map_adj]
  constructor
  · rintro (⟨_,_,_,hx,_⟩ | ⟨j,z,y,ha,hz,hy⟩)
    · exact (Sum.inl_ne_inr hx).elim
    · obtain ⟨hz',hh⟩ := place_eq_right B G S e j z hz
      have hji : j = i := congrArg Sigma.fst hh
      subst j
      have he : z = x.val := congrArg Subtype.val (heq_iff_eq.mp (Sigma.mk.inj_iff.mp hh).2)
      exact ⟨y,hy,he ▸ ha⟩
  · rintro ⟨y,hy,h⟩
    exact Or.inr ⟨i,x.val,y,h,place_new B G S e i x,hy⟩

def glue : Colored Γ :=
  ⟨Vertex B G S,gluedGraph B G S e,
    Sum.elim B.label (fun x => (G x.1).label x.2.val),
    Sum.elim B.color (fun x => (G x.1).color x.2.val)⟩

def glueEmb (i : I) : (G i).Emb (glue B G S e) where
  graph := ⟨placeInj B G S e i,by
    intro x y
    change (gluedGraph B G S e).Adj (place B G S e i x) (place B G S e i y) ↔ _
    constructor
    · intro h
      by_cases hx : x ∈ S i
      · by_cases hy : y ∈ S i
        · rw [place_old B G S e i ⟨x,hx⟩,place_old B G S e i ⟨y,hy⟩,glued_left] at h
          exact (e i).graph.map_adj_iff.mp h
        · rw [place_new B G S e i ⟨y,hy⟩] at h
          obtain ⟨z,hz,ha⟩ := (glued_incident_new B G S e i ⟨y,hy⟩ _).mp h.symm
          exact (show z = x from (placeInj B G S e i).injective hz) ▸ ha.symm
      · rw [place_new B G S e i ⟨x,hx⟩] at h
        obtain ⟨z,hz,ha⟩ := (glued_incident_new B G S e i ⟨x,hx⟩ _).mp h
        exact (show z = y from (placeInj B G S e i).injective hz) ▸ ha
    · intro h
      exact (SimpleGraph.sup_adj ..).mpr (Or.inr ((SimpleGraph.iSup_adj ..).mpr
        ⟨i,(SimpleGraph.map_adj ..).mpr ⟨x,y,h,rfl,rfl⟩⟩))⟩
  label x := by
    change Sum.elim _ _ (place B G S e i x) = _
    by_cases h : x ∈ S i
    · rw [place_old B G S e i ⟨x,h⟩]
      exact (e i).label ⟨x,h⟩
    · rw [place_new B G S e i ⟨x,h⟩]
      rfl
  color x := by
    change Sum.elim _ _ (place B G S e i x) = _
    by_cases h : x ∈ S i
    · rw [place_old B G S e i ⟨x,h⟩]
      exact (e i).color ⟨x,h⟩
    · rw [place_new B G S e i ⟨x,h⟩]
      rfl


variable {κ t ρ : Cardinal.{u}} {b : Γ → Cardinal.{u}}

def arm (v : B.verts) (i : I) : Set (Vertex B G S) :=
  {w | ∃ x : S i, (e i).graph x = v ∧ ∃ y : Fresh G S i,
    (G i).graph.Adj x.val y.val ∧ place B G S e i y.val = w}

theorem glued_left_star (v : B.verts) :
    (gluedGraph B G S e).neighborSet (.inl v) =
      Sum.inl '' B.graph.neighborSet v ∪ ⋃ i, arm B G S e v i := by
  ext w
  cases w with
  | inl w =>
    constructor
    · intro h
      exact Or.inl ⟨w,(glued_left B G S e v w).mp h,rfl⟩
    · rintro (⟨z,hz,he⟩|h)
      · exact (glued_left B G S e v w).mpr ((Sum.inl.inj he) ▸ hz)
      · obtain ⟨i,x,_,y,_,hy⟩ := Set.mem_iUnion.mp h
        exact (Sum.inr_ne_inl ((place_new B G S e i y).symm.trans hy)).elim
  | inr w =>
    rcases w with ⟨i,w⟩
    constructor
    · intro h
      obtain ⟨y,hy,ha⟩ := (glued_incident_new B G S e i w (.inl v)).mp
        (show (gluedGraph B G S e).Adj (.inl v) (.inr ⟨i,w⟩) from h).symm
      obtain ⟨hy',he⟩ := place_eq_left B G S e i y hy
      exact Or.inr (Set.mem_iUnion.mpr ⟨i,⟨⟨y,hy'⟩,he,w,ha.symm,place_new B G S e i w⟩⟩)
    · rintro (⟨z,_,he⟩|h)
      · exact (Sum.inl_ne_inr he).elim
      · obtain ⟨j,x,hx,y,ha,hy⟩ := Set.mem_iUnion.mp h
        have he : place B G S e j x.val = .inl v := (place_old B G S e j x).trans (congrArg Sum.inl hx)
        exact (SimpleGraph.sup_adj ..).mpr (Or.inr ((SimpleGraph.iSup_adj ..).mpr
          ⟨j,(SimpleGraph.map_adj ..).mpr ⟨x.val,y.val,ha,he,hy⟩⟩))

theorem arm_card (hG : ∀ i, (G i).Bound κ) (v : B.verts) (i : I) :
    Cardinal.mk (arm B G S e v i) ≤ B.label v := by
  classical
  by_cases h : ∃ x : S i, (e i).graph x = v
  · obtain ⟨x,hx⟩ := h
    have hsub : arm B G S e v i ⊆ place B G S e i '' (G i).graph.neighborSet x.val := by
      rintro w ⟨z,hz,y,ha,hy⟩
      have hzx := (e i).graph.injective (hz.trans hx.symm)
      exact ⟨y.val,hzx ▸ ha,hy⟩
    exact (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_image_le.trans
      ((hG i x.val).1.trans_eq (((e i).label x).symm.trans (congrArg B.label hx))))
  · have hz : arm B G S e v i = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun _ ⟨x,hx,_⟩ => h ⟨x,hx⟩)
    simp [hz]

theorem arm_empty_small (hclosed : ∀ i ⦃x y⦄, x ∈ S i → (G i).label x ≤ ρ →
    (G i).graph.Adj x y → y ∈ S i) (v : B.verts) (hv : B.label v ≤ ρ) (i : I) :
    arm B G S e v i = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro w ⟨x,hx,y,ha,_⟩
  exact y.property (hclosed i x.property (((e i).label x).symm.trans_le ((congrArg B.label hx).trans_le hv)) ha)

theorem glued_fresh_valency (hG : ∀ i, (G i).Bound κ) (i : I) (x : Fresh G S i) :
    valency (gluedGraph B G S e) (.inr ⟨i,x⟩) ≤ (G i).label x.val := by
  have hh : (gluedGraph B G S e).neighborSet (.inr ⟨i,x⟩) =
      place B G S e i '' (G i).graph.neighborSet x.val := by
    ext y
    exact (glued_incident_new B G S e i x y).trans
      ⟨fun ⟨z,h₁,h₂⟩ => ⟨z,h₂,h₁⟩,fun ⟨z,h₁,h₂⟩ => ⟨z,h₂,h₁⟩⟩
  rw [valency,hh]
  exact Cardinal.mk_image_le.trans (hG i _).1

theorem glued_left_valency (hB : B.Bound κ) (hG : ∀ i, (G i).Bound κ)
    (hρ : ℵ₀ ≤ ρ) (hI : Cardinal.mk I ≤ Order.succ ρ)
    (hclosed : ∀ i ⦃x y⦄, x ∈ S i → (G i).label x ≤ ρ → (G i).graph.Adj x y → y ∈ S i)
    (v : B.verts) : valency (gluedGraph B G S e) (.inl v) ≤ B.label v := by
  rw [valency,glued_left_star]
  by_cases hv : B.label v ≤ ρ
  · simp only [arm_empty_small B G S e hclosed v hv,Set.iUnion_empty,Set.union_empty]
    exact Cardinal.mk_image_le.trans (hB v).1
  · have hv' := lt_of_not_ge hv
    have hinf := hρ.trans hv'.le
    have hU : Cardinal.mk (⋃ i, arm B G S e v i) ≤ B.label v :=
      ((Cardinal.mk_iUnion_le _).trans (mul_le_mul' (hI.trans (Order.succ_le_of_lt hv'))
        (ciSup_le' (arm_card B G S e hG v)))).trans_eq (Cardinal.mul_eq_self hinf)
    exact (Cardinal.mk_union_le _ _).trans
      ((add_le_add (Cardinal.mk_image_le.trans (hB v).1) hU).trans_eq (Cardinal.add_eq_self hinf))

theorem glue_fits (hρ : ℵ₀ ≤ ρ) (hρt : ρ < t) (hI : Cardinal.mk I ≤ Order.succ ρ)
    (hB : B.Fits κ ρ b) (hG : ∀ i, (G i).Fits κ t b)
    (hclosed : ∀ i ⦃x y⦄, x ∈ S i → (G i).label x ≤ ρ → (G i).graph.Adj x y → y ∈ S i)
    (hseed : ∀ i ⦃x⦄, b ((G i).color x) ≤ ρ → x ∈ S i) :
    (glue B G S e).Fits κ t b := by
  refine ⟨?_,?_,?_⟩
  · have ht := hρ.trans hρt.le
    have hS : Cardinal.mk (Σ i, Fresh G S i) ≤ t := by
      rw [Cardinal.mk_sigma]
      exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' (hI.trans (Order.succ_le_of_lt hρt))
        (ciSup_le' fun i => (Cardinal.mk_subtype_le _).trans (hG i).1))).trans_eq (Cardinal.mul_eq_self ht)
    change Cardinal.mk (Vertex B G S) ≤ t
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact Cardinal.add_le_of_le ht (hB.1.trans hρt.le) hS
  · rintro (v|⟨i,x⟩)
    · exact ⟨glued_left_valency B G S e hB.2.1 (fun i => (hG i).2.1) hρ hI hclosed v,(hB.2.1 v).2⟩
    · exact ⟨glued_fresh_valency B G S e (fun i => (hG i).2.1) i x,((hG i).2.1 x.val).2⟩
  · intro γ
    let L := {x : B.verts // B.color x = γ}
    let R (i : I) := {x : Fresh G S i // (G i).color x.val = γ}
    let f (x : {x : (glue B G S e).verts // (glue B G S e).color x = γ}) : L ⊕ Σ i,R i :=
      match x with
      | ⟨.inl v,hv⟩ => .inl ⟨v,hv⟩
      | ⟨.inr ⟨i,z⟩,hz⟩ => .inr ⟨i,⟨z,hz⟩⟩
    let g (x : L ⊕ Σ i,R i) : Vertex B G S :=
      match x with
      | .inl v => .inl v.val
      | .inr ⟨i,z⟩ => .inr ⟨i,z.val⟩
    have hf : Function.Injective f := by
      intro x y he
      have h'' (z : {x : (glue B G S e).verts // (glue B G S e).color x = γ}) :
          g (f z) = z.val := by obtain ⟨v,_⟩ := z; cases v <;> rfl
      exact Subtype.ext ((h'' x).symm.trans ((congrArg g he).trans (h'' y)))
    by_cases hb : b γ ≤ ρ
    · have hR (i : I) (z : R i) : False := z.val.property (hseed i (by rw [z.property]; exact hb))
      let l (x : L ⊕ Σ i,R i) : L :=
        match x with
        | .inl v => v
        | .inr ⟨i,z⟩ => (hR i z).elim
      exact (Cardinal.mk_le_of_injective (f := l ∘ f) (by
        rintro ⟨(x|⟨i,x⟩),hx⟩ ⟨(y|⟨j,y⟩),hy⟩ he
        all_goals try exact (hR i ⟨x,hx⟩).elim
        all_goals try exact (hR j ⟨y,hy⟩).elim
        exact Subtype.ext (congrArg (fun z : L => Sum.inl z.val) he))).trans (hB.2.2 γ)
    · have hb' := lt_of_not_ge hb
      have hinf := hρ.trans hb'.le
      have hR (i : I) : Cardinal.mk (R i) ≤ b γ :=
        (Cardinal.mk_le_of_injective (f := fun x : R i =>
          (⟨x.val.val,x.property⟩ : {x : (G i).verts // (G i).color x = γ}))
          (fun _ _ h => Subtype.ext (Subtype.ext (congrArg
            (fun x : {x : (G i).verts // (G i).color x = γ} => x.val) h)))).trans ((hG i).2.2 γ)
      have hSig : Cardinal.mk (Σ i,R i) ≤ b γ := by
        rw [Cardinal.mk_sigma]
        exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' (hI.trans (Order.succ_le_of_lt hb'))
          (ciSup_le' hR))).trans_eq (Cardinal.mul_eq_self hinf)
      apply (Cardinal.mk_le_of_injective hf).trans
      rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
      exact Cardinal.add_le_of_le hinf (hB.2.2 γ) hSig

/-- Attach up to `ρ⁺` actual requests to one small host along their individually
closed parts. The old host's low labels gain no neighbors; no small color
gets a fresh vertex. -/
theorem attach_lowCuts (B : Colored Γ) (G : I → Colored Γ) (hρ : ℵ₀ ≤ ρ)
    (hρt : ρ < t) (hI : Cardinal.mk I ≤ Order.succ ρ)
    (hB : B.Fits κ ρ b) (hG : ∀ i, (G i).Fits κ t b)
    (f : ∀ i, ((G i).restrict ((G i).lowCut b ρ)).Emb B) :
    ∃ H : Colored Γ, H.Fits κ t b ∧ ∀ i, Nonempty ((G i).Emb H) :=
  ⟨glue B G (fun i=> (G i).lowCut b ρ) f,
    glue_fits B G (fun i=> (G i).lowCut b ρ) f hρ hρt hI hB hG
      (fun i _ _ hx hd ha => (G i).cut_closed hx hd ha) (fun i _ hx => (G i).seed_mem_cut hx),
    fun i => ⟨glueEmb B G (fun i=> (G i).lowCut b ρ) f i⟩⟩

end Glue

section Union
variable {I : Type u} (G : I → Colored Γ)

abbrev unionVertex := Σ i, (G i).verts

def union : Colored Γ :=
  ⟨unionVertex G,⨆ i, (G i).graph.map (Function.Embedding.sigmaMk i),
    fun x => (G x.1).label x.2,fun x => (G x.1).color x.2⟩

theorem union_adj (i : I) (x : (G i).verts) (p : unionVertex G) :
    (union G).graph.Adj ⟨i,x⟩ p ↔ ∃ y, (G i).graph.Adj x y ∧ (⟨i,y⟩ : unionVertex G) = p := by
  change (⨆ i, (G i).graph.map (Function.Embedding.sigmaMk i)).Adj ⟨i,x⟩ p ↔ _
  simp only [SimpleGraph.iSup_adj,SimpleGraph.map_adj]
  constructor
  · rintro ⟨j,y,z,ha,hx,hz⟩
    have hji : j = i := congrArg Sigma.fst hx
    subst j
    have he : y = x := heq_iff_eq.mp (Sigma.mk.inj_iff.mp hx).2
    exact ⟨z,he ▸ ha,hz⟩
  · rintro ⟨y,h,he⟩
    exact ⟨i,x,y,h,rfl,he⟩



def unionGraphEmb (i : I) : (G i).graph ↪g (union G).graph where
  toEmbedding := ⟨fun x => ⟨i,x⟩,fun _ _ h => heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2⟩
  map_rel_iff' := by
    intro x y
    change (union G).graph.Adj ⟨i,x⟩ ⟨i,y⟩ ↔ _
    rw [union_adj]
    exact ⟨fun ⟨z,h,hz⟩ => (show z = y from heq_iff_eq.mp (Sigma.mk.inj_iff.mp hz).2) ▸ h,
      fun h => ⟨y,h,rfl⟩⟩

def unionEmb (i : I) : (G i).Emb (union G) :=
  ⟨unionGraphEmb G i,fun _ => rfl,fun _ => rfl⟩


theorem union_fits {κ t : Cardinal.{u}} {b : Γ → Cardinal.{u}}
    (ht : ℵ₀ ≤ t) (hIt : Cardinal.mk I ≤ t)
    (hb : ∀ γ, ℵ₀ ≤ b γ) (hIb : ∀ γ, Cardinal.mk I ≤ b γ)
    (hG : ∀ i, (G i).Fits κ t b) : (union G).Fits κ t b := by
  refine ⟨?_,?_,?_⟩
  · change Cardinal.mk (Σ i, (G i).verts) ≤ t
    rw [Cardinal.mk_sigma]
    exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' hIt
      (ciSup_le' fun i => (hG i).1))).trans_eq (Cardinal.mul_eq_self ht)
  · rintro ⟨i,x⟩
    refine ⟨?_,((hG i).2.1 x).2⟩
    have he : (union G).graph.neighborSet ⟨i,x⟩ =
        (fun y : (G i).verts => (⟨i,y⟩ : unionVertex G)) '' (G i).graph.neighborSet x := by
      ext y
      exact union_adj G i x y
    change valency (union G).graph ⟨i,x⟩ ≤ (G i).label x
    change Cardinal.mk ((union G).graph.neighborSet ⟨i,x⟩) ≤ _
    rw [he]
    exact Cardinal.mk_image_le.trans (((hG i).2.1 x).1)
  · intro γ
    let f (p : {x : (union G).verts // (union G).color x = γ}) :
        Σ i, {x : (G i).verts // (G i).color x = γ} := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
    have hf : Function.Injective f := fun x y he => Subtype.ext
      (congrArg (fun z : Σ i, {x : (G i).verts // (G i).color x = γ} =>
        (⟨z.1,z.2.val⟩ : unionVertex G)) he)
    apply (Cardinal.mk_le_of_injective hf).trans
    rw [Cardinal.mk_sigma]
    exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' (hIb γ)
      (ciSup_le' fun i => (hG i).2.2 γ))).trans_eq (Cardinal.mul_eq_self (hb γ))
end Union

def Universal (H : Colored Γ) (κ t : Cardinal.{u}) (b : Γ → Cardinal.{u}) : Prop :=
  H.Fits κ t b ∧ ∀ G : Colored Γ, G.Fits κ t b → Nonempty (G.Emb H)

def HasCatalog (Γ : Type u) (κ t : Cardinal.{u}) (b : Γ → Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (G : I → Colored Γ), Cardinal.mk I ≤ t ∧
    (∀ i, (G i).Fits κ t b) ∧
    ∀ H : Colored Γ, H.Fits κ t b → ∃ i, Nonempty (H.Emb (G i))

def Intermediate (a t : Cardinal.{u}) := {ρ : t.ord.ToType //
  a ≤ (Ordinal.ToType.toOrd ρ).val.card ∧ (Ordinal.ToType.toOrd ρ).val.card.ord =
    (Ordinal.ToType.toOrd ρ).val}

def threshold {a t : Cardinal.{u}} (ρ : Intermediate a t) : Cardinal.{u} :=
  (Ordinal.ToType.toOrd ρ.val).val.card

theorem threshold_lt {a t : Cardinal.{u}} (ρ : Intermediate a t) : threshold ρ < t :=
  Cardinal.lt_ord.mp (Ordinal.ToType.toOrd ρ.val).property

def thresholdName {a t : Cardinal.{u}} (r : Cardinal.{u}) (har : a ≤ r) (hrt : r < t) : Intermediate a t :=
  ⟨Ordinal.ToType.mk ⟨r.ord,Cardinal.ord_lt_ord.mpr hrt⟩,by
    simpa using And.intro har (show r.ord = r.ord from rfl)⟩

@[simp] theorem threshold_thresholdName {a t : Cardinal.{u}} (r : Cardinal.{u}) (har : a ≤ r) (hrt : r < t) :
    threshold (thresholdName r har hrt) = r := by
  change (Ordinal.ToType.toOrd (Ordinal.ToType.mk ⟨r.ord,_⟩)).val.card = r
  simp

theorem threshold_inj {a t : Cardinal.{u}} : Function.Injective (threshold (a := a) (t := t)) := by
  intro x y h
  apply Subtype.ext
  apply Ordinal.ToType.mk.symm.injective
  exact Subtype.ext (x.property.2.symm.trans ((congrArg Cardinal.ord h).trans y.property.2))

theorem intermediate_card (α : Ordinal.{u}) {a t : Cardinal.{u}} (ha : ℵ₀ ≤ a) (ht : t < ℵ_ α) :
    Cardinal.mk (Intermediate a t) ≤ α.card := by
  have hN (x : Intermediate a t) : ∃ β : Ordinal.{u}, ℵ_ β = threshold x :=
    Cardinal.mem_range_aleph_iff.mpr (ha.trans x.property.1)
  let f (x : Intermediate a t) : α.ToType :=
    Ordinal.ToType.mk ⟨(hN x).choose,Cardinal.aleph_lt_aleph.mp
      ((hN x).choose_spec.trans_lt ((threshold_lt x).trans ht))⟩
  have hf : Function.Injective f := by
    intro x y he
    have hz := congrArg (fun z : α.ToType => (Ordinal.ToType.toOrd z).val) he
    simp [f] at hz
    exact threshold_inj ((hN x).choose_spec.symm.trans (hz ▸ (hN y).choose_spec))
  exact (Cardinal.mk_le_of_injective hf).trans_eq (Cardinal.mk_toType α)

variable {I : Type u} {a t : Cardinal.{u}}

def bucket (p : I ↪ t.ord.ToType) (hat : a < t) (i : I) : Intermediate a t :=
  thresholdName (max a (Ordinal.ToType.toOrd (p i)).val.card) (le_max_left _ _)
    (max_lt hat (Cardinal.lt_ord.mp (Ordinal.ToType.toOrd (p i)).property))

theorem bucket_card (p : I ↪ t.ord.ToType) (hat : a < t) (r : Intermediate a t) :
    Cardinal.mk {i : I // bucket p hat i = r} ≤ Order.succ (threshold r) := by
  let f (i : {i : I // bucket p hat i = r}) : (Order.succ (threshold r)).ord.ToType :=
    Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd (p i.val)).val,Cardinal.lt_ord.mpr
      ((show (Ordinal.ToType.toOrd (p i.val)).val.card ≤ threshold r from by
        have hE := congrArg threshold i.property
        simp only [bucket,threshold_thresholdName] at hE
        exact (le_max_right _ _).trans_eq hE).trans_lt (Order.lt_succ _))⟩
  have hf : Function.Injective f := by
    intro i j he
    have hz := congrArg (fun z : (Order.succ (threshold r)).ord.ToType => (Ordinal.ToType.toOrd z).val) he
    have hz' : (Ordinal.ToType.toOrd (p i.val)).val = (Ordinal.ToType.toOrd (p j.val)).val := by
      simpa only [f,Ordinal.ToType.mk.symm_apply_apply] using hz
    exact Subtype.ext (p.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext hz')))
  exact (Cardinal.mk_le_of_injective hf).trans_eq (Cardinal.mk_ord_toType _)

/-- Cardinal induction on the size ceiling. No degree is rounded up: the
strict cutoff appears only in deciding which fresh incidence may be attached. -/
theorem promote_catalog (α : Ordinal.{u}) {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (haα : α.card ≤ a) (hΓ : Cardinal.mk Γ ≤ a) (b : Γ → Cardinal.{u})
    (hb : ∀ γ, a ≤ b γ)
    (cover : ∀ t : Cardinal.{u}, a ≤ t → t < ℵ_ α → HasCatalog Γ (ℵ_ α) t b) :
    ∀ t : Cardinal.{u}, a ≤ t → t < ℵ_ α → ∃ H : Colored Γ, H.Universal (ℵ_ α) t b := by

  intro t
  induction t using WellFoundedLT.induction with
  | ind t IH =>
    intro hat ht
    obtain ⟨I,C,hI,hC,hcover⟩ := cover t hat ht
    by_cases hEq : a = t
    · subst t
      exact ⟨union C,union_fits C ha hI (fun γ => ha.trans (hb γ))
        (fun γ => hI.trans (hb γ)) hC,fun G hG => by
          obtain ⟨i,⟨f⟩⟩ := hcover G hG
          exact ⟨(unionEmb C i).comp f⟩⟩
    · have hat' : a < t := lt_of_le_of_ne hat hEq
      by_contra hU
      have hmiss (i : I) : ∃ G : Colored Γ, G.Fits (ℵ_ α) t b ∧ IsEmpty (G.Emb (C i)) := by
        by_contra hc
        push Not at hc
        apply hU
        exact ⟨C i,hC i,fun G hG => hc G hG⟩
      let G (i : I) := (hmiss i).choose
      have hG (i : I) : (G i).Fits (ℵ_ α) t b := (hmiss i).choose_spec.1
      let p : I ↪ t.ord.ToType := Classical.choice ((Cardinal.le_def _ _).mp
        (hI.trans_eq (Cardinal.mk_ord_toType t).symm))
      let J := Intermediate a t
      let I' (r : J) := {i : I // bucket p hat' i = r}
      have hGroup (r : J) : ∃ H : Colored Γ, H.Fits (ℵ_ α) t b ∧ ∀ i : I' r, Nonempty ((G i.val).Emb H) := by
        let ρ := threshold r
        have haρ : a ≤ ρ := r.property.1
        have hρt : ρ < t := threshold_lt r
        obtain ⟨B,hB,hUniv⟩ := IH ρ hρt haρ (hρt.trans ht)
        have hSmall (i : I' r) : ((G i.val).restrict ((G i.val).lowCut b ρ)).Fits (ℵ_ α) ρ b := by
          obtain ⟨hcard,hd,hb'⟩ := (G i.val).restrictFits _ (hG i.val) ((G i.val).cut_card
            (hG i.val) (ha.trans haρ) (hΓ.trans haρ))
          exact ⟨hcard,hd,fun γ => (hb' γ).trans (min_le_right _ _)⟩
        exact attach_lowCuts B (fun i : I' r => G i.val) (ha.trans haρ) hρt
          (bucket_card p hat' r) hB (fun i => hG i.val)
          (fun i => Classical.choice (hUniv _ (hSmall i)))
      let H (r : J) := (hGroup r).choose
      have hJ : Cardinal.mk J ≤ a := (intermediate_card α ha ht).trans haα
      have hFits : (union H).Fits (ℵ_ α) t b := union_fits H (ha.trans hat) (hJ.trans hat)
        (fun γ => ha.trans (hb γ)) (fun γ => hJ.trans (hb γ)) (fun r => (hGroup r).choose_spec.1)
      obtain ⟨i,⟨e⟩⟩ := hcover (union H) hFits
      let r := bucket p hat' i
      obtain ⟨f⟩ := (hGroup r).choose_spec.2 ⟨i,rfl⟩
      exact (hmiss i).choose_spec.2.false (e.comp ((unionEmb H r).comp f))


end Colored
end

#print axioms Colored.cut_card
#print axioms Colored.attach_lowCuts
#print axioms Colored.promote_catalog
end IU.Root.TwoPosition.ColorAmalgamation

