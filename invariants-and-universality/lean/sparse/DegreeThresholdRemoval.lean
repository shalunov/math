module
public import DegreeThresholdExact
public import GuestBoundedComponents

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.OneCut
open DegreeThreshold
open BlockIncidence.InternalSparse.PairedSparse
noncomputable section
variable {V : Type u} (G : SimpleGraph V) (θ : Cardinal.{u})

abbrev Low := {x : V // valency G x ≤ θ}
abbrev High := {x : V // θ < valency G x}
abbrev lowGraph := G.induce {x | valency G x ≤ θ}
abbrev Comp := (lowGraph G θ).ConnectedComponent
abbrev Contract := High G θ ⊕ Comp G θ

def root (x : Low G θ) : Comp G θ := (lowGraph G θ).connectedComponentMk x

def hits (x : High G θ) (a : Comp G θ) : Prop :=
  ∃ y : Low G θ, root G θ y = a ∧ G.Adj x.val y.val

def contractAdj : Contract G θ → Contract G θ → Prop
  | .inl x,.inl y => G.Adj x.val y.val
  | .inl x,.inr a | .inr a,.inl x => hits G θ x a
  | .inr _,.inr _ => False

def contractGraph : SimpleGraph (Contract G θ) where
  Adj := contractAdj G θ
  symm := by
    constructor
    rintro (a|a) (b|b) h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro (a|a) h
    · exact G.loopless.irrefl _ h
    · exact h

theorem component_le (hθ : ℵ₀ ≤ θ) (a : Comp G θ) :
    Cardinal.mk {y : Low G θ // root G θ y = a} ≤ θ := by
  refine SimpleGraph.ConnectedComponent.ind ?_ a
  intro x
  have he : {y : Low G θ // root G θ y = root G θ x} ≃
      {y : Low G θ // (lowGraph G θ).Reachable x y} :=
    Equiv.subtypeEquivRight (fun _ => eq_comm.trans SimpleGraph.ConnectedComponent.eq)
  change Cardinal.mk {y : Low G θ // root G θ y = root G θ x} ≤ θ
  rw [Cardinal.mk_congr he]
  apply IU.ValencyUpper.reachable_set_mk_le _ _ hθ
  intro y
  refine (Cardinal.mk_le_of_injective
    (f := fun z : (lowGraph G θ).neighborSet y =>
      (⟨z.val.val,z.property⟩ : G.neighborSet y.val)) ?_).trans y.property
  intro a b h
  exact Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet y.val => z.val) h))

theorem contract_size {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hV : Cardinal.mk V ≤ κ) :
    Cardinal.mk (Contract G θ) ≤ κ := by
  have h1 := (Cardinal.mk_subtype_le (fun x : V => θ < valency G x)).trans hV
  have h2 : Cardinal.mk (Comp G θ) ≤ κ :=
    Cardinal.mk_quot_le.trans ((Cardinal.mk_subtype_le _).trans hV)
  simp only [Contract,Cardinal.mk_sum,Cardinal.lift_id]
  exact (add_le_add h1 h2).trans_eq (Cardinal.add_eq_self hκ)

section Degree
variable (hθ : ℵ₀ ≤ θ)
include hθ

theorem contracted_low_degree (a : Comp G θ) :
    valency (contractGraph G θ) (.inr a) ≤ θ := by
  let S := {y : Low G θ // root G θ y = a}
  let T := Σ y : S, G.neighborSet y.val.val
  have hT : Cardinal.mk T ≤ θ := by
    change Cardinal.mk (Σ y : S, G.neighborSet y.val.val) ≤ θ
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ => θ) (fun y : S => y.val.property)).trans ?_
    rw [Cardinal.sum_const']
    exact (mul_le_mul' (component_le G θ hθ a) le_rfl).trans_eq (Cardinal.mul_eq_self hθ)
  refine (Cardinal.mk_le_of_injective
    (f := fun z : (contractGraph G θ).neighborSet (.inr a) =>
      match z with
      | ⟨.inl x,h⟩ => ⟨⟨h.choose,h.choose_spec.1⟩,⟨x.val,G.adj_symm h.choose_spec.2⟩⟩
      | ⟨.inr _,h⟩ => False.elim h) ?_).trans hT
  rintro ⟨(x|x),hx⟩ ⟨(y|y),hy⟩ h
  · apply Subtype.ext
    apply congrArg Sum.inl
    apply Subtype.ext
    exact congrArg (fun t : T => t.2.val) h
  · exact hy.elim
  · exact hx.elim
  · exact hx.elim

def sendNeighbor (x : High G θ) (z : G.neighborSet x.val) :
    (contractGraph G θ).neighborSet (.inl x) :=
  if h : valency G z.val ≤ θ then
    ⟨.inr (root G θ ⟨z.val,h⟩),⟨⟨z.val,h⟩,rfl,z.property⟩⟩
  else ⟨.inl ⟨z.val,lt_of_not_ge h⟩,z.property⟩

omit hθ in
theorem sendNeighbor_surj (x : High G θ) : Function.Surjective (sendNeighbor G θ x) := by
  rintro ⟨(y|a),h⟩
  · refine ⟨⟨y.val,h⟩,?_⟩
    simp [sendNeighbor,not_le.mpr y.property]
  · obtain ⟨y,hy,hxy⟩ := h
    refine ⟨⟨y.val,hxy⟩,?_⟩
    simp [sendNeighbor,y.property,hy]

def componentIndex (a : Comp G θ) : {y : Low G θ // root G θ y = a} ↪ θ.out :=
  (Cardinal.le_def _ _).mp ((component_le G θ hθ a).trans_eq (Cardinal.mk_out θ).symm) |>.some

def neighborIndex (x : High G θ) (z : G.neighborSet x.val) : θ.out :=
  if h : valency G z.val ≤ θ then componentIndex G θ hθ (root G θ ⟨z.val,h⟩) ⟨⟨z.val,h⟩,rfl⟩
  else Classical.choice (Cardinal.mk_ne_zero_iff.mp (show Cardinal.mk θ.out ≠ 0 by
    rw [Cardinal.mk_out]
    exact ne_of_gt (Cardinal.aleph0_pos.trans_le hθ)))

theorem index_injective :
    Function.Injective (fun v : Σ a : Comp G θ, {w : Low G θ // root G θ w = a} =>
      (v.1,componentIndex G θ hθ v.1 v.2)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have hab : a = b := congrArg Prod.fst h
  subst b
  have hc : x = y := (componentIndex G θ hθ a).injective (congrArg Prod.snd h)
  subst y
  rfl

theorem neighborInjection (x : High G θ) :
    Function.Injective (fun z => (sendNeighbor G θ x z,neighborIndex G θ hθ x z)) := by
  intro y z h
  have h₁ := congrArg (fun a => a.1.val) h
  have h₂ := congrArg Prod.snd h
  by_cases hy : valency G y.val ≤ θ <;> by_cases hz : valency G z.val ≤ θ
  · have hh : root G θ ⟨y.val,hy⟩ = root G θ ⟨z.val,hz⟩ := by
      simpa [sendNeighbor,hy,hz] using h₁
    have hi := index_injective G θ hθ
      (a₁ := ⟨root G θ ⟨y.val,hy⟩,⟨⟨y.val,hy⟩,rfl⟩⟩)
      (a₂ := ⟨root G θ ⟨z.val,hz⟩,⟨⟨z.val,hz⟩,rfl⟩⟩)
      (Prod.ext hh (by simpa [neighborIndex,hy,hz] using h₂))
    exact Subtype.ext (congrArg (fun a : Σ c : Comp G θ,
      {w : Low G θ // root G θ w = c} => a.2.val.val) hi)
  · simp [sendNeighbor,hy,hz] at h₁
  · simp [sendNeighbor,hy,hz] at h₁
  · apply Subtype.ext
    simpa [sendNeighbor,hy,hz] using h₁

theorem contracted_high_degree (x : High G θ) :
    valency (contractGraph G θ) (.inl x) = valency G x.val := by
  let d := valency G x.val
  let b := valency (contractGraph G θ) (.inl x)
  have hb : b ≤ d := Cardinal.mk_le_of_surjective (sendNeighbor_surj G θ x)
  have hd : d ≤ b * θ := by
    have h := Cardinal.mk_le_of_injective (neighborInjection G θ hθ x)
    rwa [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_out] at h
  have htb : θ < b := by
    by_contra! hc
    exact (not_le_of_gt x.property) (hd.trans ((mul_le_mul' hc le_rfl).trans_eq (Cardinal.mul_eq_self hθ)))
  exact hb.antisymm (hd.trans_eq ((Cardinal.mul_eq_max (hθ.trans htb.le) hθ).trans (max_eq_left htb.le)))

end Degree

def paddedContract := proxyPadGraph θ (contractGraph G θ)

def highPt (x : High G θ) : ProxyPad (V := Contract G θ) θ := .inl (.inl x)
def proxyPt (a : Comp G θ) : ProxyPad (V := Contract G θ) θ := .inl (.inr a)

theorem highPt_degree (hθ : ℵ₀ ≤ θ) (x : High G θ) :
    valency (paddedContract G θ) (highPt G θ x) = valency G x.val := by
  change valency (proxyPadGraph θ (contractGraph G θ)) (.inl (.inl x)) = _
  rw [proxy_old_degree,contracted_high_degree G θ hθ]
  exact (add_le_add le_rfl x.property.le).trans_eq (Cardinal.add_eq_self (hθ.trans x.property.le)) |>.antisymm
    (le_add_of_nonneg_right zero_le)

theorem proxyPt_degree (hθ : ℵ₀ ≤ θ) (a : Comp G θ) :
    valency (paddedContract G θ) (proxyPt G θ a) = θ := by
  change valency (proxyPadGraph θ (contractGraph G θ)) (.inl (.inr a)) = _
  rw [proxy_old_degree]
  exact ((add_le_add (contracted_low_degree G θ hθ a) le_rfl).trans_eq
    (Cardinal.add_eq_self hθ)).antisymm (le_add_of_nonneg_left zero_le)

theorem paddedContract_bounds {κ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hθκ : θ < κ)
    (hV : Cardinal.mk V ≤ κ) (hG : ∀ x, valency G x < κ) :
    Cardinal.mk (ProxyPad (V := Contract G θ) θ) ≤ κ ∧
      ∀ y, θ ≤ valency (paddedContract G θ) y ∧ valency (paddedContract G θ) y < κ := by
  have hκ := hθ.trans hθκ.le
  apply proxy_pad_bounds θ (contractGraph G θ) hθ hθκ (contract_size G θ hκ hV)
  rintro (x|a)
  · exact (contracted_high_degree G θ hθ x).trans_lt (hG x.val)
  · exact (contracted_low_degree G θ hθ a).trans_lt hθκ

section Expansion
variable (H : SimpleGraph V)

abbrev Slot := {x : V // valency H x = θ}

structure Template (p : Slot θ H) where
  inside : SimpleGraph θ.out
  boundary : Set (θ.out × V)
  valid : ∀ z ∈ boundary, H.Adj p.val z.2

abbrev Piece := Σ p : Slot θ H, Template θ H p
abbrev Expanded := High H θ ⊕ (Piece θ H × θ.out)

def expandedAdj : Expanded θ H → Expanded θ H → Prop
  | .inl x,.inl y => H.Adj x.val y.val
  | .inl x,.inr (s,i) | .inr (s,i),.inl x => (i,x.val) ∈ s.2.boundary
  | .inr (s,i),.inr (t,j) => s = t ∧ s.2.inside.Adj i j

def expandedGraph : SimpleGraph (Expanded θ H) where
  Adj := expandedAdj θ H
  symm := by
    constructor
    rintro (a|⟨s,i⟩) (b|⟨t,j⟩) h
    · exact H.adj_symm h
    · exact h
    · exact h
    · obtain ⟨he,h⟩ := h
      cases he
      exact ⟨rfl,s.2.inside.adj_symm h⟩
  loopless := by
    constructor
    rintro (x|⟨s,i⟩) h
    · exact H.loopless.irrefl _ h
    · exact s.2.inside.loopless.irrefl _ h.2

theorem template_le (hθ : ℵ₀ ≤ θ) (p : Slot θ H) :
    Cardinal.mk (Template θ H p) ≤ 2 ^ θ := by
  let F (a : Template θ H p) : Set ((θ.out × θ.out) ⊕ (θ.out × H.neighborSet p.val)) :=
    fun z => match z with
    | .inl (i,j) => a.inside.Adj i j
    | .inr (i,y) => (i,y.val) ∈ a.boundary
  have hF : Function.Injective F := by
    intro a b he
    have hi : a.inside = b.inside := by
      ext i j
      change Sum.inl (i,j) ∈ F a ↔ Sum.inl (i,j) ∈ F b
      rw [he]
    have hb : a.boundary = b.boundary := by
      ext ⟨i,y⟩
      constructor
      · intro h
        let z : (θ.out × θ.out) ⊕ (θ.out × H.neighborSet p.val) := .inr (i,⟨y,a.valid _ h⟩)
        have hz : z ∈ F a := h
        rw [he] at hz
        exact hz
      · intro h
        let z : (θ.out × θ.out) ⊕ (θ.out × H.neighborSet p.val) := .inr (i,⟨y,b.valid _ h⟩)
        have hz : z ∈ F b := h
        rw [← he] at hz
        exact hz
    cases a
    cases b
    cases hi
    cases hb
    rfl
  refine (Cardinal.mk_le_of_injective hF).trans ?_
  rw [Cardinal.mk_set,Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.mk_prod,
    Cardinal.lift_id,Cardinal.lift_id,Cardinal.lift_id,Cardinal.lift_id,
    Cardinal.mk_out,← valency,p.property,Cardinal.mul_eq_self hθ,Cardinal.add_eq_self hθ]

theorem product_template_le (hθ : ℵ₀ ≤ θ) (p : Slot θ H) :
    Cardinal.mk (Template θ H p × θ.out) ≤ 2 ^ θ := by
  have h₂ := (Cardinal.cantor θ).le
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_out]
  exact (mul_le_mul' (template_le θ H hθ p) h₂).trans_eq (Cardinal.mul_eq_self (hθ.trans h₂))

theorem expansion_size {κ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hPowκ : 2 ^ θ ≤ κ)
    (hV : Cardinal.mk V ≤ κ) : Cardinal.mk (Expanded θ H) ≤ κ := by
  have hκ := (hθ.trans (Cardinal.cantor θ).le).trans hPowκ
  have ht : Cardinal.mk (Piece θ H) ≤ κ := by
    change Cardinal.mk (Σ p : Slot θ H, Template θ H p) ≤ κ
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ => 2 ^ θ) (fun x => template_le θ H hθ x)).trans ?_
    rw [Cardinal.sum_const']
    exact (mul_le_mul' ((Cardinal.mk_subtype_le _).trans hV) hPowκ).trans_eq (Cardinal.mul_eq_self hκ)
  simp only [Expanded,Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_out]
  exact (add_le_add ((Cardinal.mk_subtype_le _).trans hV)
    ((mul_le_mul' ht ((Cardinal.cantor θ).le.trans hPowκ)).trans_eq (Cardinal.mul_eq_self hκ))).trans_eq
      (Cardinal.add_eq_self hκ)

theorem expansion_low_degree (hθ : ℵ₀ ≤ θ) (b : Piece θ H) (i : θ.out) :
    valency (expandedGraph θ H) (.inr (b,i)) ≤ θ := by
  let F (z : (expandedGraph θ H).neighborSet (.inr (b,i))) : H.neighborSet b.1.val ⊕ θ.out :=
    match z with
    | ⟨.inl x,h⟩ => .inl ⟨x.val,b.2.valid (i,x.val) h⟩
    | ⟨.inr (s,j),_⟩ => .inr j
  have hF : Function.Injective F := by
    rintro ⟨(x|⟨s,j⟩),hx⟩ ⟨(y|⟨t,k⟩),hy⟩ he
    · exact Subtype.ext (congrArg Sum.inl
        (Subtype.ext (congrArg (fun z : H.neighborSet b.1.val => z.val) (Sum.inl.inj he))))
    · contradiction
    · contradiction
    · have hs : b = s := hx.1
      have ht : b = t := hy.1
      cases hs
      cases ht
      cases Sum.inr.inj he
      rfl
  refine (Cardinal.mk_le_of_injective hF).trans ?_
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_out,← valency,b.1.property,
    Cardinal.add_eq_self hθ]

abbrev AdjacentSlot (x : High H θ) := {t : Slot θ H // H.Adj x.val t.val}

theorem expansion_high_degree (hθ : ℵ₀ ≤ θ) (hPower : 2 ^ θ = Order.succ θ) (x : High H θ) :
    valency (expandedGraph θ H) (.inl x) ≤ valency H x.val := by
  let T (p : AdjacentSlot θ H x) := Template θ H p.val × θ.out
  let F (z : (expandedGraph θ H).neighborSet (.inl x)) :
      H.neighborSet x.val ⊕ (Σ p : AdjacentSlot θ H x, T p) :=
    match z with
    | ⟨.inl y,h⟩ => .inl ⟨y.val,h⟩
    | ⟨.inr (⟨p,c⟩,i),h⟩ => .inr ⟨⟨p,H.adj_symm (c.valid (i,x.val) h)⟩,c,i⟩
  have hF : Function.Injective F := by
    rintro ⟨(y|⟨⟨p,c⟩,i⟩),hy⟩ ⟨(z|⟨⟨q,d⟩,j⟩),hz⟩ he
    · exact Subtype.ext (congrArg Sum.inl
        (Subtype.ext (congrArg (fun a : H.neighborSet x.val => a.val) (Sum.inl.inj he))))
    · contradiction
    · contradiction
    · exact Subtype.ext (congrArg Sum.inr (congrArg
        (fun a : Σ p : AdjacentSlot θ H x, T p =>
          (⟨a.1.val,a.2.1⟩,a.2.2) : (Σ p : AdjacentSlot θ H x, T p) → Piece θ H × θ.out)
        (Sum.inr.inj he)))
  have hP : Cardinal.mk (AdjacentSlot θ H x) ≤ valency H x.val :=
    Cardinal.mk_le_of_injective (f := fun p : AdjacentSlot θ H x =>
      (⟨p.val.val,p.property⟩ : H.neighborSet x.val))
      (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun a : H.neighborSet x.val => a.val) e)))
  have hPow : 2 ^ θ ≤ valency H x.val := hPower.trans_le (Order.succ_le_of_lt x.property)
  have hD := hθ.trans x.property.le
  refine (Cardinal.mk_le_of_injective hF).trans ?_
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_sigma]
  have ha := Cardinal.sum_le_sum _ (fun _ => 2 ^ θ)
    (fun p : AdjacentSlot θ H x => product_template_le θ H hθ p.val)
  rw [Cardinal.sum_const'] at ha
  exact (add_le_add le_rfl (ha.trans ((mul_le_mul' hP hPow).trans_eq
    (Cardinal.mul_eq_self hD)))).trans_eq (Cardinal.add_eq_self hD)

end Expansion

section Lift
variable {W : Type u} {H : SimpleGraph W} (hθ : ℵ₀ ≤ θ)
variable (f : paddedContract G θ ↪g H) (hf : PreservesValency (paddedContract G θ) H f)

def highLift (x : High G θ) : High H θ :=
  ⟨f (highPt G θ x), x.property.trans_eq ((highPt_degree G θ hθ x).symm.trans (hf _))⟩

def proxyLift (a : Comp G θ) : Slot θ H :=
  ⟨f (proxyPt G θ a),(hf _).symm.trans (proxyPt_degree G θ hθ a)⟩

theorem highLift_inj : Function.Injective (highLift G θ hθ f hf) := by
  intro a b he
  exact Sum.inl.inj (Sum.inl.inj (f.injective (congrArg (fun x : High H θ => x.val) he)))

theorem proxyLift_inj : Function.Injective (proxyLift G θ hθ f hf) := by
  intro a b he
  exact Sum.inr.inj (Sum.inl.inj (f.injective (congrArg (fun x : Slot θ H => x.val) he)))

theorem highLift_adj (x y : High G θ) :
    H.Adj (highLift G θ hθ f hf x).val (highLift G θ hθ f hf y).val ↔ G.Adj x.val y.val :=
  f.map_adj_iff

abbrev Portion (a : Comp G θ) := {x : Low G θ // root G θ x = a}

def package (a : Comp G θ) : Template θ H (proxyLift G θ hθ f hf a) where
  inside := (G.induce Set.univ).comap (fun y : Portion G θ a =>
    ⟨y.val.val,Set.mem_univ _⟩) |>.map (componentIndex G θ hθ a)
  boundary := {p | ∃ y : Portion G θ a, ∃ x : High G θ,
    componentIndex G θ hθ a y = p.1 ∧ (highLift G θ hθ f hf x).val = p.2 ∧ G.Adj y.val.val x.val}
  valid := by
    rintro ⟨i,w⟩ ⟨y,x,_,hx,hxy⟩
    rw [← hx]
    exact f.map_adj_iff.mpr (show hits G θ x a from ⟨y.val,y.property,G.adj_symm hxy⟩)

def piece (a : Comp G θ) : Piece θ H :=
  ⟨proxyLift G θ hθ f hf a,package G θ hθ f hf a⟩

theorem piece_inj : Function.Injective (piece G θ hθ f hf) := by
  intro a b he
  exact proxyLift_inj G θ hθ f hf (congrArg Sigma.fst he)

theorem inside_iff (a : Comp G θ) (x y : Portion G θ a) :
    (package G θ hθ f hf a).inside.Adj (componentIndex G θ hθ a x) (componentIndex G θ hθ a y)
    ↔ G.Adj x.val.val y.val := by
  change (SimpleGraph.map (componentIndex G θ hθ a : Portion G θ a → θ.out) _).Adj _ _ ↔ _
  rw [SimpleGraph.map_adj (componentIndex G θ hθ a)]
  constructor
  · rintro ⟨s,t,h,hs,ht⟩
    have he := (componentIndex G θ hθ a).injective hs
    have he' := (componentIndex G θ hθ a).injective ht
    subst s
    subst t
    exact h
  · intro h
    exact ⟨x,y,h,rfl,rfl⟩

theorem boundary_iff (a : Comp G θ) (x : Portion G θ a) (y : High G θ) :
    (componentIndex G θ hθ a x,(highLift G θ hθ f hf y).val) ∈
         (package G θ hθ f hf a).boundary ↔ G.Adj x.val.val y.val := by
  constructor
  · rintro ⟨s,t,h1,h2,h3⟩
    have hs := (componentIndex G θ hθ a).injective h1
    have ht := highLift_inj G θ hθ f hf (Subtype.ext h2)
    subst s
    subst t
    exact h3
  · exact fun h => ⟨x,y,rfl,rfl,h⟩

def lowLift (x : Low G θ) : Expanded θ H :=
  .inr (piece G θ hθ f hf (root G θ x),componentIndex G θ hθ (root G θ x) ⟨x,rfl⟩)

def finalMap (x : V) : Expanded θ H :=
  if hx : valency G x ≤ θ then lowLift G θ hθ f hf ⟨x,hx⟩
  else .inl (highLift G θ hθ f hf ⟨x,lt_of_not_ge hx⟩)

theorem finalMap_low (x : Low G θ) :
    finalMap G θ hθ f hf x.val = lowLift G θ hθ f hf x := by
  simp [finalMap,x.property]

theorem finalMap_high (x : High G θ) :
    finalMap G θ hθ f hf x.val = .inl (highLift G θ hθ f hf x) := by
  simp [finalMap,not_le.mpr x.property]

theorem lowLift_inj : Function.Injective (lowLift G θ hθ f hf) := by
  intro x y h
  have h₁ := Sum.inr.inj h
  have h₂ := piece_inj G θ hθ f hf (congrArg Prod.fst h₁)
  have hi := index_injective G θ hθ
    (a₁ := ⟨root G θ x,⟨x,rfl⟩⟩) (a₂ := ⟨root G θ y,⟨y,rfl⟩⟩)
    (Prod.ext h₂ (congrArg (fun a : Piece θ H × θ.out => a.2) h₁))
  exact congrArg (fun a : Σ c : Comp G θ, Portion G θ c => a.2.val) hi

theorem lowLift_portion (a : Comp G θ) (x : Portion G θ a) :
    lowLift G θ hθ f hf x.val = .inr (piece G θ hθ f hf a,componentIndex G θ hθ a x) := by
  rcases x with ⟨x,rfl⟩
  rfl

theorem lowLift_adj_exact (x y : Low G θ) :
    (expandedGraph θ H).Adj (lowLift G θ hθ f hf x) (lowLift G θ hθ f hf y) ↔ G.Adj x.val y.val := by
  have hQ (h : root G θ x = root G θ y) :
      (expandedGraph θ H).Adj (lowLift G θ hθ f hf x) (lowLift G θ hθ f hf y)
        ↔ G.Adj x.val y.val := by
    let a := root G θ x
    let x' : Portion G θ a := ⟨x,rfl⟩
    let y' : Portion G θ a := ⟨y,h.symm⟩
    change (expandedGraph θ H).Adj (lowLift G θ hθ f hf x'.val) (lowLift G θ hθ f hf y'.val) ↔ _
    rw [lowLift_portion G θ hθ f hf a x',lowLift_portion G θ hθ f hf a y']
    change (piece G θ hθ f hf a = piece G θ hθ f hf a ∧
      (package G θ hθ f hf a).inside.Adj (componentIndex G θ hθ a x') (componentIndex G θ hθ a y')) ↔ _
    exact and_iff_right_of_imp (fun _ => rfl) |>.trans (inside_iff G θ hθ f hf a x' y')
  constructor
  · intro h
    have he : piece G θ hθ f hf (root G θ x) = piece G θ hθ f hf (root G θ y) := h.1
    exact (hQ (piece_inj G θ hθ f hf he)).mp h
  · intro h
    have he : root G θ x = root G θ y := SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (G := lowGraph G θ) h)
    exact (hQ he).mpr h

def finalEmb : G ↪g expandedGraph θ H where
  toFun := finalMap G θ hθ f hf
  inj' := by
    intro x y h
    by_cases hx : valency G x ≤ θ <;> by_cases hy : valency G y ≤ θ
    · simp only [finalMap,hx,hy,dite_eq_left] at h
      exact congrArg (fun z : Low G θ => z.val) (lowLift_inj G θ hθ f hf h)
    · simp [finalMap,hx,hy,lowLift] at h
    · simp [finalMap,hx,hy,lowLift] at h
    · simp [finalMap,hx,hy] at h
      exact congrArg (fun z : High G θ => z.val) (highLift_inj G θ hθ f hf h)
  map_rel_iff' := by
    intro x y
    change (expandedGraph θ H).Adj (finalMap G θ hθ f hf x) (finalMap G θ hθ f hf y) ↔ _
    by_cases hx : valency G x ≤ θ <;> by_cases hy : valency G y ≤ θ
    · simp only [finalMap,hx,hy,dite_eq_left]
      exact lowLift_adj_exact G θ hθ f hf ⟨x,hx⟩ ⟨y,hy⟩
    · simp [finalMap,hx,hy]
      exact boundary_iff G θ hθ f hf (root G θ ⟨x,hx⟩) ⟨⟨x,hx⟩,rfl⟩ ⟨y,lt_of_not_ge hy⟩
    · simp [finalMap,hx,hy]
      exact (boundary_iff G θ hθ f hf (root G θ ⟨y,hy⟩) ⟨⟨y,hy⟩,rfl⟩ ⟨x,lt_of_not_ge hx⟩).trans
        ⟨G.adj_symm,G.adj_symm⟩
    · simp [finalMap,hx,hy]
      exact highLift_adj G θ hθ f hf ⟨x,lt_of_not_ge hx⟩ ⟨y,lt_of_not_ge hy⟩

theorem low_neighbors_in_image (x : Low G θ)
    (z : (expandedGraph θ H).neighborSet (lowLift G θ hθ f hf x)) :
    ∃ y, G.Adj x.val y ∧ finalMap G θ hθ f hf y = z.val := by
  let a := root G θ x
  let i := componentIndex G θ hθ a (⟨x,rfl⟩ : Portion G θ a)
  rcases z with ⟨(y|⟨s,j⟩),hz⟩
  · obtain ⟨v,w,hv,hw,hvw⟩ := hz
    have hV : v = (⟨x,rfl⟩ : Portion G θ a) := (componentIndex G θ hθ a).injective hv
    exact ⟨w.val,(congrArg (fun z : Portion G θ a => z.val.val) hV) ▸ hvw,
      (finalMap_high G θ hθ f hf w).trans (congrArg Sum.inl (Subtype.ext hw))⟩
  · have hpa : piece G θ hθ f hf a = s := hz.1
    subst s
    have hi : (package G θ hθ f hf a).inside.Adj i j := hz.2
    rw [show (package G θ hθ f hf a).inside = SimpleGraph.map (componentIndex G θ hθ a)
      ((G.induce Set.univ).comap (fun y : Portion G θ a => ⟨y.val.val,Set.mem_univ _⟩)) from rfl,
      SimpleGraph.map_adj (componentIndex G θ hθ a)] at hi
    obtain ⟨v,w,hvw,hv,hw⟩ := hi
    have hV : v = (⟨x,rfl⟩ : Portion G θ a) := (componentIndex G θ hθ a).injective hv
    refine ⟨w.val.val,?_ ,?_⟩
    · subst v
      exact hvw
    · rw [finalMap_low G θ hθ f hf w.val,lowLift_portion G θ hθ f hf a w,hw]

theorem final_exact (hPower : 2 ^ θ = Order.succ θ) :
    PreservesValency G (expandedGraph θ H) (finalEmb G θ hθ f hf) := by
  intro x
  let e := finalEmb G θ hθ f hf
  let r (y : G.neighborSet x) : (expandedGraph θ H).neighborSet (e x) :=
    ⟨e y.val,e.map_adj_iff.mpr y.property⟩
  have hle : valency G x ≤ valency (expandedGraph θ H) (e x) :=
    Cardinal.mk_le_of_injective (f := r) (fun _ _ h =>
      Subtype.ext (e.injective (congrArg (fun z : (expandedGraph θ H).neighborSet (e x) => z.val) h)))
  refine hle.antisymm ?_
  change valency (expandedGraph θ H) (finalMap G θ hθ f hf x) ≤ valency G x
  by_cases hx : valency G x ≤ θ
  · let y : Low G θ := ⟨x,hx⟩
    rw [show x = y.val from rfl,finalMap_low G θ hθ f hf y]
    let F (z : G.neighborSet y.val) : (expandedGraph θ H).neighborSet (lowLift G θ hθ f hf y) :=
      ⟨finalMap G θ hθ f hf z.val,by
        rw [← finalMap_low G θ hθ f hf y]
        exact (finalEmb G θ hθ f hf).map_adj_iff.mpr z.property⟩
    exact Cardinal.mk_le_of_surjective (f := F) (by
      intro z
      obtain ⟨w,hw,he⟩ := low_neighbors_in_image G θ hθ f hf y z
      exact ⟨⟨w,hw⟩,Subtype.ext he⟩)
  · let y : High G θ := ⟨x,lt_of_not_ge hx⟩
    rw [show x = y.val from rfl,finalMap_high G θ hθ f hf y]
    exact (expansion_high_degree θ H hθ hPower (highLift G θ hθ f hf y)).trans_eq
      ((hf (highPt G θ y)).symm.trans (highPt_degree G θ hθ y))

end Lift

/-- The internal degree-preserving cover predicate used to define the printed
number v: both guest and host have size at most kappa and degrees below it. -/
def AllInternalCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G H : CappedGraph κ) => UnrootedValMode false G.val H.val) q

def contractCode {κ θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hθκ : θ < κ)
    (G : CappedGraph κ) : HighGuest κ θ := by
  let g := G.val.graph
  let h := paddedContract_bounds g θ hθ hθκ G.val.cardVertsLe G.property
  let e := GraphCode.normalIso (paddedContract g θ) h.1
  let Z := GraphCode.ofGraph (paddedContract g θ) h.1
  have hh (x : Z.verts) : valency Z.graph x = valency (paddedContract g θ) (e.symm x) :=
    valency_iso e.symm x
  exact ⟨⟨Z,fun x => (hh x).trans_lt (h.2 (e.symm x)).2⟩,
    fun x => (h.2 (e.symm x)).1.trans_eq (hh x).symm⟩

def expansionCode {κ θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hθκ : θ < κ)
    (hBank : 2 ^ θ < κ) (hPower : 2 ^ θ = Order.succ θ) (H : CappedGraph κ) :
    CappedGraph κ := by
  let h := expansion_size θ H.val.graph hθ hBank.le H.val.cardVertsLe
  let Y := GraphCode.ofGraph (expandedGraph θ H.val.graph) h
  let e := GraphCode.normalIso (expandedGraph θ H.val.graph) h
  refine ⟨Y,fun y => ?_⟩
  rw [show valency Y.graph y = valency (expandedGraph θ H.val.graph) (e.symm y) from
    valency_iso e.symm y]
  rcases e.symm y with (x|⟨s,i⟩)
  · exact (expansion_high_degree θ H.val.graph hθ hPower x).trans_lt (H.property x.val)
  · exact (expansion_low_degree θ H.val.graph hθ s i).trans_lt hθκ

theorem high_governs_all {κ θ q : Cardinal.{u}} (hκ : κ.IsSingular)
    (hθ : ℵ₀ ≤ θ) (hθκ : θ < κ) (hPower : 2 ^ θ = Order.succ θ)
    (h : HighInternalCover κ θ q) : AllInternalCover κ q := by
  have hBank : 2 ^ θ < κ := hPower.trans_lt (Order.IsSuccLimit.succ_lt hκ.isSuccLimit hθκ)
  apply cofinalAt_of_coding (contractCode hθ hθκ) (expansionCode hθ hθκ hBank hPower) ?_ q h
  rintro G H ⟨f,hf,_⟩
  let g := G.val.graph
  let e := GraphCode.normalIso (paddedContract g θ)
    (paddedContract_bounds g θ hθ hθκ G.val.cardVertsLe G.property).1
  let f' := f.comp e.toEmbedding
  have hf' : PreservesValency (paddedContract g θ) H.val.graph f' :=
    fun x => (valency_iso e x).trans (hf (e x))
  let d := GraphCode.normalIso (expandedGraph θ H.val.graph)
    (expansion_size θ H.val.graph hθ hBank.le H.val.cardVertsLe)
  let j := finalEmb g θ hθ f' hf'
  exact ⟨d.toEmbedding.comp j,fun x => (final_exact g θ hθ f' hf' hPower x).trans (valency_iso d _),
    fun h => Bool.noConfusion h⟩

theorem all_governs_bip {κ q : Cardinal.{u}} (h : AllInternalCover κ q) : BipCover κ q :=
  cofinalAt_of_coding (fun G : BipGuest κ => G.val) (fun H : CappedGraph κ => H.val)
    (fun _ _ h => h) q h

theorem high_restrict {κ δ θ q : Cardinal.{u}} (hθ : δ ≤ θ)
    (h : HighInternalCover κ δ q) : HighInternalCover κ θ q :=
  cofinalAt_of_coding
    (fun G : HighGuest κ θ => (⟨G.val,fun x => hθ.trans (G.property x)⟩ : HighGuest κ δ))
    id (fun _ _ h => h) q h

/-- Corollary 17.6.4, uni:val:onecut, in the stronger exact form at
every family-size budget: V_(≥θ) = B_* = bip_3(κ) = v(κ).
The diameter-three hosts remain arbitrary; the two other cover classes
use internal capped hosts, as in the printed definitions. -/
theorem uni_val_onecut {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hθ : κ.ord.cof ≤ θ) (hθκ : θ < κ) (hPower : 2 ^ θ = Order.succ θ) (q : Cardinal.{u}) :
    (HighInternalCover κ θ q ↔ BalancedCover κ q) ∧
    (BalancedCover κ q ↔ BipCover κ q) ∧
    (BipCover κ q ↔ AllInternalCover κ q) := by
  have h₁ := high_governs_all hκ ((cof_infinite hκ).trans hθ) hθκ hPower (q := q)
  have h₂ := all_governs_bip (κ := κ) (q := q)
  have h₃ := bip_cover_restrict_balanced (κ := κ) (q := q)
  have h₄ := fun h => high_restrict hθ (balanced_governs_high hκ h) (q := q)
  exact ⟨⟨fun h => h₃ (h₂ (h₁ h)),h₄⟩,⟨fun h => h₂ (h₁ (h₄ h)),h₃⟩,
    ⟨fun h => h₁ (h₄ (h₃ h)),h₂⟩⟩

/-- Literal equality of the least cardinal budgets, given by the
infimum of their identical spectra. -/
theorem uni_val_onecut_numbers {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hθ : κ.ord.cof ≤ θ) (hθκ : θ < κ) (hPower : 2 ^ θ = Order.succ θ) :
    sInf {q | HighInternalCover κ θ q} = sInf {q | BalancedCover κ q} ∧
    sInf {q | BalancedCover κ q} = sInf {q | BipCover κ q} ∧
    sInf {q | BipCover κ q} = sInf {q | AllInternalCover κ q} := by
  exact ⟨congrArg sInf (Set.ext (fun q => (uni_val_onecut hκ hθ hθκ hPower q).1)),
    congrArg sInf (Set.ext (fun q => (uni_val_onecut hκ hθ hθκ hPower q).2.1)),
    congrArg sInf (Set.ext (fun q => (uni_val_onecut hκ hθ hθκ hPower q).2.2))⟩

#print axioms contract_size
#print axioms contracted_high_degree
#print axioms paddedContract_bounds
#print axioms template_le
#print axioms expansion_high_degree
#print axioms final_exact
#print axioms uni_val_onecut
#print axioms uni_val_onecut_numbers

end
end IU.Root.OneCut
