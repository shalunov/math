import IU1643DCuts

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

/-- One relation in this universe enumerates, by its sections,
all subsets of X that occur in this universe. -/
def Catalog (W : Option V) (X J : V) :=
  SomeIn W fun c => Every W fun z =>
    ∃ j ∈ J, ∀ x ∈ X, x ∈ z ↔ ZFSet.pair j x ∈ c

open IUActualGroundForcing.Membership in
def catForm := (E fun c => IUActualGroundForcing.Membership.A fun z =>
  Eb (bound 1) fun j => Ab (bound 0) fun x =>
    equiv (member x z) (member (pack j x) c)) 2

theorem cat_eval (W X J : V) : catForm.eval W [J,X] ↔ Catalog (some W) X J := Iff.rfl

theorem ambient_cat (X J : V) (h : 2 ^ X.card ≤ J.card) : Catalog none X J := by
  rw [← ZFSet.card_powerset,← Cardinal.lift_le.{1},← ZFSet.cardinalMk_coe_sort,
    ← ZFSet.cardinalMk_coe_sort,Cardinal.le_def] at h
  obtain ⟨i⟩ := h
  let c := ZFSet.range fun p : Σ s : ↥X.powerset, ↥s.val => ZFSet.pair (i p.1).val p.2.val
  refine ⟨c,fun z => ?_⟩
  let u : ↥X.powerset := ⟨X ∩ z,ZFSet.mem_powerset.mpr fun _ e => (ZFSet.mem_inter.mp e).1⟩
  refine ⟨_,(i u).property,?_⟩
  intro x hx
  constructor
  · intro e
    exact ZFSet.mem_range.mpr ⟨⟨u,⟨x,ZFSet.mem_inter.mpr ⟨hx,e⟩⟩⟩,rfl⟩
  · intro e
    obtain ⟨⟨s,y⟩,a⟩ := ZFSet.mem_range.mp e
    obtain ⟨b,rfl⟩ := ZFSet.pair_inj.mp a
    have eq : s = u := i.injective (Subtype.ext b)
    subst s
    exact (ZFSet.mem_inter.mp y.property).2

variable {D : Book} {M : Set V} {G : Set P}

theorem ground_cat (g : Ground D M G) (d : Domains M) (a : GCH) (n : ℕ) :
    Catalog (some (world g)) (lower M n) (lower M (max 2 (n+1))) := by
  have hj : imageV (H n) ∈ M := by rw [catalog_level]; exact d.lower _
  have t := transfer g catForm (l := [imageV (H n),imageV (L n)]) (by simp [elem,hj,d.lower])
  have h : 2 ^ (imageV (L n)).card ≤ (imageV (H n)).card := by
    have b (α : Type) : (imageV α).card = #α := carrier_card _
    rw [b,b,a _ (infiniteL _),label_card (max (succ ℵ₁) (succ #(L n)))]
    exact le_max_right _ _
  have e : ambient [imageV (H n),imageV (L n)] catForm := ambient_cat _ _ h
  have b : Catalog (some (world g)) (lower M n) (sizeAt M (H n)) := t.mpr e
  rw [catalog_level] at b
  exact b

theorem extension_cat (g : Ground D M G) (a : ExtensionPowers g) (n : ℕ) :
    Catalog (some (extensionM g)) (lower M n) (lower M (max 2 (n+1))) := by
  suffices Catalog (some (extensionM g)) (lower M n) (sizeAt M (H n)) by
    rw [catalog_level] at this
    exact this
  obtain ⟨C,hC,r⟩ := a n
  refine ⟨C,hC,?_⟩
  intro z hz
  obtain ⟨j,hj,s⟩ := r z hz
  refine ⟨_,node_axis (i := encode _) (x := j) hj,?_⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := lift_axis hu
  have e := s x hx
  rw [coord,π_pair g hj hx] at e
  exact e

end
end InvariantsUniversality.FixedMoving.Decoder
