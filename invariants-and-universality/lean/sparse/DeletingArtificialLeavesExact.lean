module
public import MenuNormalizationExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph SimpleGraph.Walk
universe u
namespace IU.Root.BlockIncidence.AdjoinedLeaves
open CountablePackets
noncomputable section
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
variable (s : Set V) (t : Set W)

def LeafOutside : Prop := ∀ z ∉ s, ∀ {x y}, G.Adj z x → G.Adj z y → x = y

theorem path_stays (hs : LeafOutside (G:=G) s)
    {x y : V} (p : G.Walk x y) (hP : p.IsPath) (hx : x ∈ s) (hy : y ∈ s) :
    ∀ w ∈ p.support, w ∈ s := by
  induction p with
  | nil => simpa
  | @cons x y z h p ih =>
    have hD := List.nodup_cons.mp hP.support_nodup
    have hY : y ∈ s := by
      cases p with
      | nil => exact hy
      | cons h' p =>
        by_contra hn
        have he := hs y hn h.symm h'
        exact hD.1 (he.symm ▸ List.mem_cons_of_mem _ p.start_mem_support)
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact hx
    · exact ih (Walk.IsPath.mk' hD.2) hY hy w hw

theorem isometric_induce (hs : LeafOutside (G:=G) s) :
    PreservesEDist (G.induce s) G (fun x : s => x.val) := by
  intro x y
  let hHom : G.induce s →g G := ⟨Subtype.val,fun h => h⟩
  apply le_antisymm ?_ ?_
  · by_cases hX : (G.induce s).Reachable x y
    · obtain ⟨q,hq⟩ := hX.exists_walk_length_eq_edist
      exact (q.map hHom).edist_le.trans (by rw [length_map,hq])
    · rw [edist_eq_top_of_not_reachable hX]
      exact le_top
  · by_cases hR : G.Reachable x.val y.val
    · obtain ⟨p,hp,hlen⟩ := hR.exists_path_of_dist
      let q := p.induce s (path_stays s hs p hp x.property y.property)
      have hh : q.length = p.length := by
        have he := congrArg Walk.length (p.map_induce (path_stays s hs p hp x.property y.property))
        rwa [length_map] at he
      exact q.edist_le.trans (by rw [hh,hlen,hR.coe_dist_eq_edist])
    · rw [edist_eq_top_of_not_reachable hR,edist_eq_top_of_not_reachable]
      exact fun h => hR (h.map hHom)

def restrict (f : G ↪g H) (h : ∀ x : s, f x.val ∈ t) : G.induce s ↪g H.induce t :=
  ⟨⟨fun x => ⟨f x.val,h x⟩,fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))⟩,f.map_rel_iff⟩

theorem restrict_metric (f : G ↪g H) (h : ∀ x : s, f x.val ∈ t)
    (hs : LeafOutside (G:=G) s) (ht : LeafOutside (G:=H) t)
    (hM : PreservesEDist G H f) :
    PreservesEDist (G.induce s) (H.induce t) (restrict s t f h) := by
  intro x y
  exact (isometric_induce t ht (restrict s t f h x) (restrict s t f h y)).symm.trans
    ((hM x.val y.val).trans (isometric_induce s hs x y))

def RemovedAt (x : V) := { y : G.neighborSet x // y.val ∉ s }

def degreeSplit (x : s) :
    ((G.induce s).neighborSet x ⊕ RemovedAt (G:=G) s x.val) ≃ G.neighborSet x.val := by
  let e : (G.induce s).neighborSet x ≃ { y : G.neighborSet x.val // y.val ∈ s } :=
    ⟨fun y => ⟨⟨y.val.val,y.property⟩,y.val.property⟩,
     fun y => ⟨⟨y.val.val,y.property⟩,y.val.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Equiv.sumCongr e (Equiv.refl _)).trans (Equiv.sumCompl _)

theorem degree_sum (x : s) :
    valency (G.induce s) x + Cardinal.mk (RemovedAt (G:=G) s x.val) = valency G x.val := by
  simpa only [valency,Cardinal.mk_sum,Cardinal.lift_id] using Cardinal.mk_congr (degreeSplit s x)

theorem cancel_small_correction {a b c : Cardinal.{u}} (hc : c < ℵ₀) (h : a + c = b + c) : a = b := by
  by_cases ha : ℵ₀ ≤ a
  · have hb : ℵ₀ ≤ b := by
      by_contra hn
      have hh : b + c < ℵ₀ := Cardinal.add_lt_of_lt (le_refl ℵ₀) (lt_of_not_ge hn) hc
      exact hh.not_ge (ha.trans (h ▸ le_add_right le_rfl))
    simpa only [Cardinal.add_eq_left ha (hc.le.trans ha),Cardinal.add_eq_left hb (hc.le.trans hb)] using h
  · have hb : b < ℵ₀ := by
      by_contra hn
      have hh : a + c < ℵ₀ := Cardinal.add_lt_of_lt (le_refl ℵ₀) (lt_of_not_ge ha) hc
      exact hh.not_ge ((le_of_not_gt hn).trans (h.symm ▸ le_add_right le_rfl))
    have hh := congrArg Cardinal.toNat h
    rw [Cardinal.toNat_add (lt_of_not_ge ha) hc,Cardinal.toNat_add hb hc] at hh
    exact ((Cardinal.cast_toNat_of_lt_aleph0 (lt_of_not_ge ha)).symm.trans
      (congrArg (fun n : ℕ => (n : Cardinal.{u})) (Nat.add_right_cancel hh))).trans
      (Cardinal.cast_toNat_of_lt_aleph0 hb)

theorem restrict_degree (f : G ↪g H) (h : ∀ x : s, f x.val ∈ t)
    (hD : ∀ x : s, valency G x.val = valency H (f x.val))
    (hF : ∀ x : s, Cardinal.mk (RemovedAt (G:=G) s x.val) < ℵ₀)
    (hB : ∀ x : s, Cardinal.mk (RemovedAt (G:=G) s x.val) =
      Cardinal.mk (RemovedAt (G:=H) t (f x.val))) :
    PreservesValency (G.induce s) (H.induce t) (restrict s t f h) := by
  intro x
  apply cancel_small_correction (hF x)
  exact (degree_sum s x).trans ((hD x).trans ((degree_sum t (restrict s t f h x)).symm.trans
    (congrArg (fun d => valency (H.induce t) (restrict s t f h x) + d) (hB x).symm)))

theorem restrict_full (f : G ↪g H) (h : ∀ x : s, f x.val ∈ t)
    (x : s) (hF : FillsStar G H f x.val)
    (hR : ∀ z, f z ∈ t → z ∈ s) :
    FillsStar (G.induce s) (H.induce t) (restrict s t f h) x := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (restrict s t f h).toHom.map_adj hz
  · intro hy
    have hY : y.val ∈ H.neighborSet (f x.val) := hy
    rw [← hF] at hY
    obtain ⟨z,hz,he⟩ := hY
    have hguard : z ∈ s := by
      exact hR z (he.symm ▸ y.property)
    exact ⟨⟨z,hguard⟩,hz,Subtype.ext he⟩

#print axioms restrict_metric
#print axioms restrict_degree
#print axioms restrict_full
end
end IU.Root.BlockIncidence.AdjoinedLeaves
