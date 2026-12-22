module
public import WrhoUpper

@[expose] public section
open scoped Cardinal
universe u

namespace IU.ValencyUpper.EarlierFiniteBudget
open IU.Root
noncomputable section

def EarlierFinite {X : Type u} (G : SimpleGraph X) : Prop :=
  ∃ r : X → X → Prop, IsWellOrder X r ∧ ∀ x, {y | G.Adj x y ∧ r y x}.Finite

theorem EarlierFinite.induce {X : Type u} {G : SimpleGraph X} (h : EarlierFinite G)
    (S : Set X) : EarlierFinite (G.induce S) := by
  obtain ⟨r, hOrd, hFin⟩ := h
  let s : S → S → Prop := InvImage r Subtype.val
  let e : s ↪r r := ⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩
  let := hOrd
  refine ⟨s,e.isWellOrder,?_⟩
  intro x
  change (Subtype.val ⁻¹' {y | G.Adj x.val y ∧ r y x.val}).Finite
  exact Set.Finite.preimage Subtype.val_injective.injOn (hFin x.val)

abbrev RoundVertex (X : Type u) := ULift.{u} ℕ × X

abbrev LabelCode (X : Type u) := (X × Finset (RoundVertex X)) ↪ X

theorem roundVertex_card {X : Type u} (hX : ℵ₀ ≤ Cardinal.mk X) :
    Cardinal.mk (RoundVertex X) = Cardinal.mk X := by
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id, Cardinal.mk_uLift,Cardinal.mk_nat,
    Cardinal.lift_aleph0,Cardinal.mul_eq_max le_rfl hX,max_eq_right hX]

def labelCode {X : Type u} (hX : ℵ₀ ≤ Cardinal.mk X) : LabelCode X := by
  letI : Infinite (RoundVertex X) :=
    Cardinal.infinite_iff.mpr ((roundVertex_card hX).symm ▸ hX)
  apply Classical.choice
  apply (Cardinal.le_def _ _).mp
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_finset_of_infinite,
    roundVertex_card hX,Cardinal.mul_eq_max hX hX,max_self]

def sees {X : Type u} (code : LabelCode X) (a b : RoundVertex X) : Prop :=
  a.1.down < b.1.down ∧ ∃ t F, b.2 = code (t,F) ∧ a ∈ F

def roundGraph {X : Type u} (code : LabelCode X) : SimpleGraph (RoundVertex X) where
  Adj a b := sees code a b ∨ sees code b a
  symm := ⟨by intro a b h; exact h.symm⟩
  loopless := ⟨fun a h => (Nat.lt_irrefl _) (h.elim And.left And.left)⟩

section Guest
variable {V X : Type u} (G : SimpleGraph V) (r : V → V → Prop)
  (wf : WellFounded r) (prior : ∀ v, {w | G.Adj v w ∧ r w v}.Finite)
  (tag : V ↪ X) (code : LabelCode X)

def predecessor (x : V) := { y : V // G.Adj x y ∧ r y x }

@[instance_reducible] def predFinite (x : V) : Fintype (predecessor G r x) := (prior x).fintype

def nextRound (x : V) (previous : (y : V) → r y x → RoundVertex X) : RoundVertex X :=
  letI : Fintype (predecessor G r x) := predFinite G r prior x
  letI : DecidableEq (RoundVertex X) := Classical.decEq _
  let points : predecessor G r x → RoundVertex X := fun y => previous y.val y.property.2
  ⟨ULift.up (1 + Finset.univ.sup (fun y => (points y).1.down)),
    code (tag x, Finset.univ.image points)⟩

def guestAddress : V → RoundVertex X := wf.fix (nextRound G r prior tag code)

theorem guestAddress_eq (x : V) :
    guestAddress G r wf prior tag code x =
      nextRound G r prior tag code x (fun y _ => guestAddress G r wf prior tag code y) :=
  wf.fix_eq _ x

theorem guestAddress_inj : Function.Injective (guestAddress G r wf prior tag code) := by
  intro x y h
  rw [guestAddress_eq G r wf prior tag code x, guestAddress_eq G r wf prior tag code y] at h
  apply tag.injective
  exact congrArg Prod.fst (code.injective (congrArg Prod.snd h))

theorem guestAddress_sees (x y : V) :
    sees code (guestAddress G r wf prior tag code x) (guestAddress G r wf prior tag code y) ↔
      G.Adj y x ∧ r x y := by
  let f := guestAddress G r wf prior tag code
  let : Fintype (predecessor G r y) := predFinite G r prior y
  let : DecidableEq (RoundVertex X) := Classical.decEq _
  let Q : Finset (predecessor G r y) := Finset.univ
  let T := Q.image (fun z => f z.val)
  have hY : f y = (ULift.up (1 + Q.sup (fun z => (f z.val).1.down)),code (tag y,T)) := by
    exact guestAddress_eq G r wf prior tag code y
  change sees code (f x) (f y) ↔ _
  constructor
  · intro ⟨_, t, F, heq, hx⟩
    have hEq : T = F := congrArg Prod.snd (code.injective ((congrArg Prod.snd hY).symm.trans heq))
    rw [← hEq] at hx
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hx
    have hzx : z.val = x := guestAddress_inj G r wf prior tag code hz
    simpa [← hzx] using z.property
  · intro h
    let z : predecessor G r y := ⟨x,h⟩
    have hZ : z ∈ Q := Finset.mem_univ _
    have hle : (f x).1.down ≤ Q.sup (fun z => (f z.val).1.down) :=
      Finset.le_sup (f := fun z => (f z.val).1.down) hZ
    refine ⟨?_,tag y,T,congrArg Prod.snd hY,Finset.mem_image.mpr ⟨z,hZ,rfl⟩⟩
    rw [hY]
    change (f x).1.down < 1 + Q.sup (fun z => (f z.val).1.down)
    omega

def roundEmbedding (hOrd : IsWellOrder V r) : G ↪g roundGraph code where
  toEmbedding := ⟨guestAddress G r wf prior tag code, guestAddress_inj G r wf prior tag code⟩
  map_rel_iff' := by
    intro x y
    change (sees code (guestAddress G r wf prior tag code x) (guestAddress G r wf prior tag code y) ∨
      sees code (guestAddress G r wf prior tag code y) (guestAddress G r wf prior tag code x)) ↔ G.Adj x y
    rw [guestAddress_sees,guestAddress_sees]
    refine ⟨fun h => h.elim (fun a => a.1.symm) And.left,?_⟩
    intro h
    let := hOrd
    rcases trichotomous_of r x y with hr | he | hr
    · exact Or.inl ⟨h.symm,hr⟩
    · exact (h.ne he).elim
    · exact Or.inr ⟨h,hr⟩

end Guest

def layerRelabel (b : Cardinal.{u}) (hb : ℵ₀ ≤ b) :
    RoundVertex b.ord.ToType ≃ b.ord.ToType := by
  apply Classical.choice
  exact Cardinal.eq.mp (roundVertex_card (X := b.ord.ToType) ((Cardinal.mk_ord_toType b).symm ▸ hb))

def layerGraph (b : Cardinal.{u}) (hb : ℵ₀ ≤ b) : SimpleGraph b.ord.ToType :=
  (roundGraph (labelCode (X := b.ord.ToType) ((Cardinal.mk_ord_toType b).symm ▸ hb))).map (layerRelabel b hb)

theorem layer_receives (b : Cardinal.{u}) (hb : ℵ₀ ≤ b) {V : Type u} (G : SimpleGraph V)
    (hV : Cardinal.mk V ≤ b) (h : EarlierFinite G) : Nonempty (G ↪g layerGraph b hb) := by
  obtain ⟨r,hOrd,hF⟩ := h
  let := hOrd
  let p : V ↪ b.ord.ToType := Classical.choice ((Cardinal.le_def _ _).mp ((Cardinal.mk_ord_toType b).symm ▸ hV))
  exact ⟨(SimpleGraph.Iso.map (layerRelabel b hb) _).toEmbedding.comp
    (roundEmbedding G r IsWellOrder.wf hF p _ hOrd)⟩

#print axioms roundEmbedding
#print axioms layer_receives

abbrev κω : Cardinal.{u} := ℵ_ (Ordinal.omega0 : Ordinal.{u})

theorem earlier_finite_aleph_omega_upper (q : Cardinal.{u}) (Z : Type u)
    (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ ℵ₀)
    (hGlobal : GlobalSubsetCover Z (κω : Cardinal.{u}) κω q) :
    ∃ E : CountedCappedFamily (κω : Cardinal.{u}) q,
      ∀ (V : Type u) (G : SimpleGraph V), Cardinal.mk V ≤ κω →
        (∀ x, valency G x < κω) → EarlierFinite G → E.Covers G := by
  let c := (2 : Cardinal.{u}) ^ ℵ₀
  let p := if c < κω then c else ℵ₀
  let k := Order.succ p
  have hSing : (κω : Cardinal.{u}).IsSingular := Cardinal.isSingular_aleph_omega0
  have hω : ℵ₀ < (κω : Cardinal.{u}) := hSing.aleph0_le.lt_of_ne
    (fun h => Cardinal.not_isSingular_aleph0 (h.symm ▸ hSing))
  have hp : p < κω := by dsimp [p]; split <;> assumption
  have hk : k < κω := hSing.isSuccLimit.succ_lt hp
  have hθk : ℵ₀ < k := by
    apply lt_of_le_of_lt ?_ (Order.lt_succ p)
    dsimp [p]; split
    · exact (Cardinal.cantor ℵ₀).le
    · exact le_rfl
  have hLate : c < κω → c ≤ k := fun h =>
    (show c ≤ p by simp [p,h]).trans (Order.le_succ p)
  let U (j : SuccessorEntry (κω : Cardinal.{u}) k) :
      SimpleGraph (entryScale j).ord.ToType :=
    layerGraph (entryScale j) (hθk.le.trans j.property.1)
  obtain ⟨E,hE⟩ := wrho_tuple_host_budget Ordinal.omega0 k p κω q hSing
    (by simp [Ordinal.card_omega0]) hθk hk rfl wrho_ladder_at_omega hLate Z hZ le_rfl hGlobal U
  refine ⟨E,fun V G hV hd hG => hE V G hV hd (fun j => ?_) ?_⟩
  · exact Classical.choice (layer_receives (entryScale j) (hθk.le.trans j.property.1) _
      (mk_filteredLevel_le (graphEnumeration G κω hV) (hθk.le.trans j.property.1))
      (hG.induce _))
  · -- The entire exceptional collection injects into the guest's vertices.
    let C (x : V) : Set V := {y | (countableDegreeGraph G).Reachable x y}
    have hSet : UpperWrhoExceptional G ⊆ Set.range C := by
      rintro T ⟨⟨x,_,h⟩,_⟩
      exact ⟨x,h.symm⟩
    exact (Cardinal.mk_le_mk_of_subset hSet).trans (Cardinal.mk_range_le.trans hV)

abbrev EarlierFiniteCapped (κ : Cardinal.{u}) :=
  {G : WrhoCappedCode κ // EarlierFinite G.val.graph}

theorem finiteEarlier_E_aleph_omega (Z : Type u)
    (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ ℵ₀) :
    CofinalAt
      (fun (G : EarlierFiniteCapped (κω : Cardinal.{u}))
        (H : WrhoCappedCode (κω : Cardinal.{u})) =>
        ∃ f : G.val.val.graph ↪g H.val.graph,
          PreservesValency G.val.val.graph H.val.graph f)
      (wrhoRealCoverNumber Z (κω : Cardinal.{u}) κω) := by
  obtain ⟨E,hE⟩ := earlier_finite_aleph_omega_upper
    (wrhoRealCoverNumber Z κω κω) Z hZ (wrhoRealCoverNumber_attained Z le_rfl)
  let host (i : E.Index) : WrhoCappedCode κω := by
    let H := GraphCode.ofGraph (E.graph i) (E.size i)
    let iso := GraphCode.normalIso (E.graph i) (E.size i)
    exact ⟨H,fun x => (valency_iso iso.symm x).trans_lt (E.degree i (iso.symm x))⟩
  refine ⟨Set.range host,Cardinal.mk_range_le.trans E.count,fun G => ?_⟩
  have hV : Cardinal.mk G.val.val.verts ≤ κω :=
    (Cardinal.mk_subtype_le G.val.val.verts).trans_eq (Cardinal.mk_out κω)
  obtain ⟨i,f,hf⟩ := hE _ G.val.val.graph hV G.val.property G.property
  let iso := GraphCode.normalIso (E.graph i) (E.size i)
  exact ⟨host i,⟨i,rfl⟩,iso.toEmbedding.comp f,fun x => (hf x).trans (valency_iso iso (f x))⟩

#print axioms earlier_finite_aleph_omega_upper
#print axioms finiteEarlier_E_aleph_omega

end
end IU.ValencyUpper.EarlierFiniteBudget
