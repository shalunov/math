module
public import DecoratedRayPrefixed
public import SparseInternalMetric

@[expose] public section

open scoped Cardinal
universe u
namespace IU.Root.BlockIncidence.InternalSparse.ConnectedRealLower
open SimpleGraph SimpleGraph.Walk SparseConnector InternalMetric UniformSubdivision

noncomputable section

def finiteGraph {V : Type u} (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ valency G x < ℵ₀ ∧ valency G y < ℵ₀
  symm.symm := by intro x y h; exact ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless.irrefl := fun x h => h.1.ne rfl

theorem finite_graph_receives_ray {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    {s : ℕ → Bool} (g : DecoratedRay.{u} s →g G) (hg : Function.Injective g)
    (low : ∀ x, valency G (g x) < ℵ₀)
    (exhaust : ∀ x y, G.Adj (g x) y → valency G y < ℵ₀ → ∃ z, (DecoratedRay s).Adj x z ∧ g z = y)
    (f : G →g H) (hf : Function.Injective f) (hv : PreservesValency G H f) :
    (ULift.up s) ∈ RealizedRayCodes (finiteGraph H) := by
  have fa (x : RayVertex.{u} s) : FillsStar G H f (g x) := by
    let : Finite (G.neighborSet (g x)) := Cardinal.lt_aleph0_iff_finite.mp (low x)
    exact fillsStar_of_finite G H f hf hv (g x)
  let e : DecoratedRay s →g finiteGraph H :=
    ⟨fun x => f (g x),fun {x y} h =>
      ⟨f.map_adj (g.map_adj h),(hv (g x)).symm ▸ low x,(hv (g y)).symm ▸ low y⟩⟩
  have he : Function.Injective e := hf.comp hg
  refine ⟨e,he,fun x => ?_⟩
  change Cardinal.mk ((DecoratedRay s).neighborSet x) = Cardinal.mk ((finiteGraph H).neighborSet (e x))
  let a : (DecoratedRay s).neighborSet x ↪ (finiteGraph H).neighborSet (e x) := ⟨e.mapNeighborSet x,fun _ _ h => Subtype.ext (he (congrArg Subtype.val h))⟩
  apply Cardinal.mk_congr
  refine Equiv.ofBijective a ⟨a.injective,?_⟩
  intro y
  obtain ⟨t,ht,hty⟩ := neighbor_preimage_of_fillsStar f (fa x) y.property.1
  obtain ⟨z,hz,rfl⟩ := exhaust x t ht ((hv t).trans_lt (hty.symm ▸ y.property.2.2))
  exact ⟨⟨z,hz⟩,Subtype.ext hty⟩

theorem cycleFree_of_lower_unique {V : Type u} {G : SimpleGraph V} (rank : V → ℕ)
    (h : ∀ ⦃v x y⦄, G.Adj v x → G.Adj v y → rank x ≤ rank v → rank y ≤ rank v → x = y) :
    CycleFree G := by
  classical
  intro x p hp
  have existsMax (L : List V) (hn : L ≠ []) :
      ∃ m ∈ L, ∀ x ∈ L, rank x ≤ rank m := by
    induction L with
    | nil => exact (hn rfl).elim
    | cons a t ih =>
      by_cases ht : t = []
      · subst t
        exact ⟨a,by simp,by simp⟩
      · obtain ⟨m,hm,hM⟩ := ih ht
        rcases le_total (rank a) (rank m) with ha|ha
        · refine ⟨m,List.mem_cons_of_mem _ hm,fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl|hx
          · exact ha
          · exact hM x hx
        · refine ⟨a,by simp,fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl|hx
          · exact le_rfl
          · exact (hM x hx).trans ha
  obtain ⟨m,hm,hM⟩ := existsMax p.support p.support_ne_nil
  let r := p.rotate m hm
  have hr := hp.rotate hm
  have hs : r.snd ∈ p.support := (mem_support_rotate_iff p m hm).mp (r.getVert_mem_support 1)
  have ht : r.penultimate ∈ p.support := (mem_support_rotate_iff p m hm).mp
    (r.getVert_mem_support (r.length-1))
  exact hr.snd_ne_penultimate (h (r.adj_snd hr.not_nil) (r.adj_penultimate hr.not_nil).symm
    (hM _ hs) (hM _ ht))

abbrev MarkedVertex (s : ℕ → Bool) := RayVertex.{u} s ⊕ Option (ULift.{u} ℕ)

def gate (s : ℕ → Bool) : MarkedVertex s := .inr none

def markedAdj {s : ℕ → Bool} : MarkedVertex s → MarkedVertex s → Prop
  | .inl x,.inl y => (DecoratedRay s).Adj x y
  | .inl x,.inr j | .inr j,.inl x => x = RayVertex.spine 0 ∧ j = none
  | .inr j,.inr k => (j = none ∧ k.isSome) ∨ (k = none ∧ j.isSome)

def marked (s : ℕ → Bool) : SimpleGraph (MarkedVertex.{u} s) where
  Adj := markedAdj
  symm.symm := by
    rintro (x|x) (y|y) h
    · exact (show (DecoratedRay s).Adj x y from h).symm
    · exact h
    · exact h
    · exact (show (x = none ∧ y.isSome) ∨ (y = none ∧ x.isSome) from h).symm
  loopless.irrefl := by
    rintro (x|x) h
    · exact (show (DecoratedRay s).Adj x x from h).ne rfl
    · have hx : (x = none ∧ x.isSome) ∨ (x = none ∧ x.isSome) := h
      rcases hx with ⟨rfl,h⟩|⟨rfl,h⟩ <;> exact Bool.noConfusion h

def markedIn (s : ℕ → Bool) : DecoratedRay.{u} s ↪g marked s where
  toEmbedding := ⟨Sum.inl,Sum.inl_injective⟩
  map_rel_iff' := Iff.rfl

theorem marked_connected (s : ℕ → Bool) : (marked.{u} s).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨gate s,?_⟩
  rintro (x|(_|k))
  · have he : (marked s).Adj (gate s) (markedIn s (.spine 0)) := ⟨rfl,rfl⟩
    exact he.reachable.trans ((ray_root_reaches x).map (markedIn s).toHom)
  · exact Reachable.rfl
  · exact (show (marked s).Adj (gate s) (.inr (some k)) from Or.inl ⟨rfl,rfl⟩).reachable

theorem marked_card_le (s : ℕ → Bool) : Cardinal.mk (MarkedVertex.{u} s) ≤ ℵ₀ := by
  let e : RayVertex.{u} s → ULift.{u} (ℕ × ℕ)
    | .spine n => ⟨(n,0)⟩
    | .leaf n k => ⟨(n,k.val+1)⟩
  have he : Function.Injective e := by
    intro x y h
    have h1 := congrArg (fun z : ULift.{u} (ℕ × ℕ) => z.down.1) h
    have h2 := congrArg (fun z : ULift.{u} (ℕ × ℕ) => z.down.2) h
    cases x with
    | spine n =>
      cases y with
      | spine m => exact congrArg RayVertex.spine h1
      | leaf m k =>
        change 0 = k.val+1 at h2
        omega
    | leaf n k =>
      cases y with
      | spine m =>
        change k.val+1 = 0 at h2
        omega
      | leaf m l =>
        change n = m at h1
        subst m
        change k.val+1 = l.val+1 at h2
        have hkl : k = l := Fin.ext (Nat.add_right_cancel h2)
        subst l
        rfl
  have hRay : Cardinal.mk (RayVertex.{u} s) ≤ ℵ₀ :=
    (Cardinal.mk_le_of_injective he).trans_eq (by simp)
  have hPad : Cardinal.mk (Option (ULift.{u} ℕ)) = ℵ₀ := by
    rw [Cardinal.mk_option, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0,
      Cardinal.add_one_eq le_rfl]
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,hPad,Cardinal.add_eq_max' le_rfl]
  exact max_le hRay le_rfl

theorem marked_gate_high (s : ℕ → Bool) : ℵ₀ ≤ valency (marked.{u} s) (gate s) := by
  let f (j : ULift.{u} ℕ) : (marked s).neighborSet (gate s) :=
    ⟨.inr (some j),Or.inl ⟨rfl,rfl⟩⟩
  have hf : Function.Injective f := fun _ _ h => Option.some.inj (Sum.inr.inj (congrArg Subtype.val h))
  simpa only [valency,Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0] using
    Cardinal.mk_le_of_injective hf

theorem marked_ray_low (s : ℕ → Bool) (x : RayVertex.{u} s) :
    valency (marked s) (markedIn s x) < ℵ₀ := by
  have hRay : ((DecoratedRay s).neighborSet x).Finite := by
    let := ray_finite_neighborSet x
    exact Set.toFinite _
  have hS : (insert (gate s) (markedIn s '' (DecoratedRay s).neighborSet x)).Finite :=
    (hRay.image _).insert _
  apply Cardinal.lt_aleph0_iff_finite.mpr
  apply (hS.subset ?_).to_subtype
  rintro (y|k) h
  · exact Or.inr ⟨y,h,rfl⟩
  · exact Or.inl (congrArg Sum.inr h.2)

def localRank {s : ℕ → Bool} : MarkedVertex.{u} s → ℕ
  | .inr none => 0
  | .inr (some _) => 1
  | .inl (.spine n) => n+1
  | .inl (.leaf n _) => n+2

def localParent {s : ℕ → Bool} (x : MarkedVertex.{u} s) : MarkedVertex s :=
  match x with
  | .inr _ => gate s
  | .inl (.spine 0) => gate s
  | .inl (.spine (n+1)) => .inl (.spine n)
  | .inl (.leaf n _) => .inl (.spine n)

theorem marked_parent {s : ℕ → Bool} {x y : MarkedVertex.{u} s}
    (h : (marked s).Adj x y) (hr : localRank y ≤ localRank x) : y = localParent x := by
  rcases x with (x|(_|k)) <;> rcases y with (y|(_|l))
  · cases x with
    | spine n =>
      cases y with
      | spine m =>
        change n+1=m ∨ m+1=n at h
        change m+1≤n+1 at hr
        cases n with
        | zero => omega
        | succ n =>
          have hm : m = n := by omega
          subst m
          rfl
      | leaf m _ =>
        change n=m at h
        subst m
        change n+2≤n+1 at hr
        omega
    | leaf n _ =>
      cases y with
      | spine m =>
        change m=n at h
        subst m
        rfl
      | leaf _ _ => exact h.elim
  · obtain ⟨rfl,_⟩ := (show x = RayVertex.spine 0 ∧ (_ : Option (ULift.{u} ℕ)) = none from h)
    rfl
  · exact (Option.some_ne_none _ h.2).elim
  · obtain ⟨rfl,_⟩ := (show y = RayVertex.spine 0 ∧ (_ : Option (ULift.{u} ℕ)) = none from h)
    exact (by omega : ¬ 1 ≤ 0) hr |>.elim
  · rfl
  · exact (by omega : ¬ 1 ≤ 0) hr |>.elim
  · exact (Option.some_ne_none _ h.2).elim
  · rfl
  · exact (h.elim (fun h => Option.some_ne_none _ h.1) (fun h => Option.some_ne_none _ h.1)).elim

theorem gate_has_no_lower {s : ℕ → Bool} {y : MarkedVertex.{u} s}
    (h : (marked s).Adj (gate s) y) (hy : localRank y ≤ localRank (gate s)) : False :=
  (marked s).loopless.irrefl _ ((marked_parent h hy) ▸ h)

section Guests

abbrev BinaryCode : Type u := ULift.{u} (ℕ → Bool)

theorem binaryCode_card : Cardinal.mk BinaryCode.{u} = (2 : Cardinal.{u}) ^ ℵ₀ := by
  simp [Cardinal.mk_uLift, Cardinal.lift_power]

variable {J : Type u} {L : J → Type u} {S : Set BinaryCode.{u}} (iS : S ↪ Leaves L)

def rayAttach :=
  attach (fun i : S => marked i.val.down) (crown L) (fun i => gate i.val.down)
    (iS.trans (leafEmbedding L))

def attachIn (i : S) : marked i.val.down ↪g rayAttach iS :=
  oldIn (fun i : S => marked i.val.down) (crown L) (fun i => gate i.val.down)
    (iS.trans (leafEmbedding L)) i

def rayIntoAttach (i : S) : DecoratedRay i.val.down ↪g rayAttach iS :=
  (attachIn iS i).comp (markedIn _)

theorem attach_connected_rays : (rayAttach iS).Connected :=
  attach_connected _ _ _ _ (crown_connected L) (fun _ => marked_connected _)

theorem attach_rays_size {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hS : Cardinal.mk S ≤ κ)
    (hJ : Cardinal.mk J ≤ κ) (hLeaves : Cardinal.mk (Leaves L) = κ) :
    Cardinal.mk (Attached (X := fun i : S => MarkedVertex i.val.down) (Z := Crown L)) = κ :=
  attach_size hκ hS (fun i => (marked_card_le i.val.down).trans hκ) (crown_size L hκ hJ hLeaves)

theorem attach_rays_capped {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hJ : Cardinal.mk J < κ)
    (hL : ∀ j, Cardinal.mk (L j) < κ) :
    ∀ x, valency (rayAttach iS) x < κ := by
  apply attach_cap _ _ _ _ hκ.le _ (crown_strict_cap _ hκ.le hJ hL)
  intro i x
  exact ((Cardinal.mk_subtype_le ((marked i.val.down).neighborSet x)).trans
    (marked_card_le i.val.down)).trans_lt hκ

theorem attach_ray_low (i : S) (x : RayVertex.{u} i.val.down) :
    valency (rayAttach iS) (rayIntoAttach iS i x) < ℵ₀ := by
  change valency (rayAttach iS) (attachIn iS i (markedIn _ x)) < ℵ₀
  have he : (markedIn.{u} i.val.down x : MarkedVertex i.val.down) ≠ gate i.val.down :=
    Sum.inl_ne_inr
  have hf := old_fillsStar (fun i : S => marked i.val.down) (crown L) (fun i => gate i.val.down)
    (iS.trans (leafEmbedding L)) i he
  change (attachIn iS i) '' (marked i.val.down).neighborSet (markedIn _ x) =
    (rayAttach iS).neighborSet (attachIn iS i (markedIn _ x)) at hf
  rw [valency,← hf,Cardinal.mk_image_eq (attachIn iS i).injective]
  exact marked_ray_low _ x

theorem attach_ray_exhaust (i : S) (x : RayVertex.{u} i.val.down) {y}
    (hy : (rayAttach iS).Adj (rayIntoAttach iS i x) y)
    (hLow : valency (rayAttach iS) y < ℵ₀) :
    ∃ z, (DecoratedRay i.val.down).Adj x z ∧ rayIntoAttach iS i z = y := by
  have he : (markedIn.{u} i.val.down x : MarkedVertex i.val.down) ≠ gate i.val.down :=
    Sum.inl_ne_inr
  have hf := old_fillsStar (fun i : S => marked i.val.down) (crown L) (fun i => gate i.val.down)
    (iS.trans (leafEmbedding L)) i he
  obtain ⟨z,hz,rfl⟩ := neighbor_preimage_of_fillsStar (attachIn iS i).toHom hf hy
  cases z with
  | inl z => exact ⟨z,hz,rfl⟩
  | inr z =>
    have hz' : x = RayVertex.spine 0 ∧ z = none := hz
    obtain ⟨_,rfl⟩ := hz'
    have he : ℵ₀ ≤ valency (rayAttach iS) (attachIn iS i (gate _)) :=
      (marked_gate_high _).trans (Cardinal.mk_le_of_injective
        ((attachIn iS i).mapNeighborSet (gate _)).injective)
    exact (hLow.not_ge he).elim

def crownRank : Crown L → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr _) => 2

def crownParent (q : Crown L) : Crown L :=
  match q with
  | none => none
  | some (.inl _) => none
  | some (.inr l) => crownCentre L l.1

theorem crown_lower_parent {x y : Crown L} (h : (crown L).Adj x y)
    (hy : crownRank y ≤ crownRank x) : y = crownParent x := by
  rcases x with (_|(j|x)) <;> rcases y with (_|(k|y))
  all_goals try exact (show False from h).elim
  all_goals try rfl
  · exact ((by omega : ¬ 1 ≤ 0) hy).elim
  · exact ((by omega : ¬ 2 ≤ 1) hy).elim
  · exact (congrArg (crownCentre L) (show k = x.1 from h))

def totalRank : Attached (X := fun i : S => MarkedVertex i.val.down) (Z := Crown L) → ℕ
  | .inl p => 3 + localRank p.2
  | .inr q => crownRank q

def totalParent (x : Attached (X := fun i : S => MarkedVertex i.val.down) (Z := Crown L)) :
    Attached (X := fun i : S => MarkedVertex i.val.down) (Z := Crown L) :=
  by
    classical
    exact match x with
    | .inl p => if p.2 = gate p.1.val.down then .inr (crownLeaf L (iS p.1))
      else .inl ⟨p.1,localParent p.2⟩
    | .inr q => .inr (crownParent q)

theorem total_lower_parent {x y} (h : (rayAttach iS).Adj x y)
    (hy : (totalRank y : ℕ) ≤ totalRank x) : y = totalParent iS x := by
  classical
  rcases x with (⟨i,x⟩|x) <;> rcases y with (⟨j,y⟩|y)
  · have he : (sigmaGraph (fun i : S => marked i.val.down)).Adj ⟨i,x⟩ ⟨j,y⟩ := h
    obtain ⟨hi,hAdj⟩ := he
    change i = j at hi
    subst j
    have hxy : (marked i.val.down).Adj x y := hAdj
    have hr : localRank y ≤ localRank x := Nat.le_of_add_le_add_left hy
    have hx : x ≠ gate i.val.down := fun hx =>
      gate_has_no_lower (hx ▸ hxy) (hx ▸ hr)
    simp [totalParent,hx,marked_parent hxy hr]
  · have hh : y = crownLeaf L (iS i) ∧ x = gate i.val.down := h
    obtain ⟨rfl,rfl⟩ := hh
    simp [totalParent]
  · have hh : x = crownLeaf L (iS j) ∧ y = gate j.val.down := h
    obtain ⟨rfl,rfl⟩ := hh
    exact (by omega : ¬ (3+0) ≤ 2) hy |>.elim
  · exact congrArg Sum.inr (crown_lower_parent h hy)

theorem attach_rays_cycleFree : CycleFree (rayAttach iS) :=
  cycleFree_of_lower_unique totalRank (fun {_ _ _} hx hy hxr hyr =>
    (total_lower_parent iS hx hxr).trans (total_lower_parent iS hy hyr).symm)

end Guests

theorem goodBlocks_of_cycleFree {V : Type u} {G : SimpleGraph V} {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hFree : CycleFree G) : GoodBlocks κ G := by
  intro K hK
  have hS : Subsingleton K.edgeSet := by
    by_contra! hn
    obtain ⟨b,rfl⟩ := (OrdinaryBlocks.maximal_iff_piece G K).mp hK
    obtain ⟨e,he⟩ := OrdinaryBlocks.tag_representative G b
    have hMem : e.val ∈ (OrdinaryBlocks.piece G b).edgeSet :=
      (OrdinaryBlocks.mem_piece_edges_iff G e).mpr he
    have hB : G.IsBridge e.val :=
      (SimpleGraph.isBridge_iff_forall_cycle_notMem e.property).mpr (fun _ c hc => (hFree c hc).elim)
    exact SplitCompletion.nontrivial_tag_no_bridge hn e.val hMem hB
  exact trivialBlock_profile hκ hK.2.1 hS

abbrev CodePacket (κ : Cardinal.{u}) := {S : Set BinaryCode.{u} // Cardinal.mk S ≤ κ}

def RealCodeCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (S T : CodePacket κ) => S.val ⊆ T.val) q

theorem sparse_ray_packet_received {κ : Cardinal.{u}} (hκ : κ.IsSingular) (S : CodePacket κ) :
    ∃ G : InternalSparseBase κ, ∀ (W : Type u) (H : SimpleGraph W),
      WeakValencyEmbedding G.val.val.graph H → S.val ⊆ RealizedRayCodes (finiteGraph H) := by
  let hlt := singular_aleph0_lt hκ
  obtain ⟨J,L,hJ,hL,hLeaves⟩ := singular_leaf_bank hκ
  let slot : S.val ↪ Leaves L := Classical.choice
    ((Cardinal.le_def _ _).mp (S.property.trans_eq hLeaves.symm))
  let F := rayAttach slot
  have Fsize := attach_rays_size (L := L) hκ.aleph0_le S.property hJ.le hLeaves
  let X := GraphCode.ofGraph F Fsize.le
  let e := GraphCode.normalIso F Fsize.le
  have hBlocks := good_of_iso e (goodBlocks_of_cycleFree hlt (attach_rays_cycleFree slot))
  have hGconn := (attach_connected_rays slot).map e.toHom e.surjective
  let G : InternalSparseBase κ := ⟨
    ⟨X,fun x => (valency_iso e.symm x).trans_lt (attach_rays_capped slot hlt hJ hL _)⟩,
    (Cardinal.mk_congr e.toEquiv).symm.trans Fsize,hGconn,
    fun K hK => ⟨(hBlocks K hK).size,(hBlocks K hK).diameter⟩,
    internalMin_of_good hBlocks⟩
  refine ⟨G,fun W H h s hs => ?_⟩
  obtain ⟨f,hf,hv⟩ := h
  let i : S.val := ⟨s,hs⟩
  let f' := f.comp e.toHom
  have hi : Function.Injective f' := hf.comp e.injective
  have hfv : PreservesValency F H f' := fun x =>
    (valency_iso e x).trans (hv (e x))
  exact finite_graph_receives_ray (rayIntoAttach slot i).toHom (rayIntoAttach slot i).injective
    (attach_ray_low slot i) (fun x _ h hh => attach_ray_exhaust slot i x h hh) f' hi hfv

theorem sparse_subdivision_arbitrary_induced_lower {κ q : Cardinal.{u}} (hκ : κ.IsSingular) (n : ℕ)
    (hCover : CofinalAt
      (fun (G : InternalSparseBase κ) (H : GraphCode κ) =>
        InducedValencyEmbedding (subdivideGraphCode hκ.aleph0_le n G.val.val).graph H.graph) q) :
    RealCodeCover κ q := by
  let encode (S : CodePacket κ) := (sparse_ray_packet_received hκ S).choose
  let decode (H : GraphCode κ) : CodePacket κ :=
    ⟨RealizedRayCodes (finiteGraph (corridorGraphCode (n+1) H).graph),
      (mk_realizedRayCodes_le _).trans H.cardVertsLe⟩
  apply cofinalAt_of_coding encode decode _ q hCover
  intro S H h
  exact (sparse_ray_packet_received hκ S).choose_spec _ _
    (subdivision_to_weakValency hκ.aleph0_le n h)

#print axioms finite_graph_receives_ray
#print axioms attach_rays_cycleFree
#print axioms sparse_ray_packet_received
#print axioms sparse_subdivision_arbitrary_induced_lower

def sparseRealNumber (κ : Cardinal.{u}) : Cardinal.{u} := sInf {q | RealCodeCover κ q}

theorem sparseRealNumber_le {κ q : Cardinal.{u}} (h : RealCodeCover κ q) :
    sparseRealNumber κ ≤ q := csInf_le (OrderBot.bddBelow _) h

theorem sparse_internal_arbitrary_E_lower {κ q : Cardinal.{u}} (hκ : κ.IsSingular)
    (n : ℕ) (M : Bool)
    (h : CofinalAt
      (fun (G : InternalSparseBase κ) (H : GraphCode κ) =>
        UnrootedValMode M (subdivideGraphCode hκ.aleph0_le n G.val.val) H) q) :
    sparseRealNumber κ ≤ q := by
  apply sparseRealNumber_le
  apply sparse_subdivision_arbitrary_induced_lower hκ n
  obtain ⟨F,hF,hC⟩ := h
  refine ⟨F,hF,fun G => ?_⟩
  obtain ⟨H,hH,f,hf,_⟩ := hC G
  exact ⟨H,hH,f,hf⟩

theorem sparse_ordinary_arbitrary_E_lower {κ q : Cardinal.{u}} (hκ : κ.IsSingular)
    (n : ℕ) (M : Bool)
    (h : CofinalAt
      (fun (G : OrdinaryBlocks.OrdinarySparseBase κ) (H : GraphCode κ) =>
        UnrootedValMode M (subdivideGraphCode hκ.aleph0_le n G.val.val) H) q) :
    sparseRealNumber κ ≤ q := by
  apply sparse_internal_arbitrary_E_lower hκ n M
  apply cofinalAt_of_coding (fun G : InternalSparseBase κ =>
    (⟨G.val,G.property.1,G.property.2.1,G.property.2.2.1⟩ : OrdinaryBlocks.OrdinarySparseBase κ))
      id (fun _ _ hh => hh) q h

#print axioms sparse_internal_arbitrary_E_lower
#print axioms sparse_ordinary_arbitrary_E_lower

end
end IU.Root.BlockIncidence.InternalSparse.ConnectedRealLower
