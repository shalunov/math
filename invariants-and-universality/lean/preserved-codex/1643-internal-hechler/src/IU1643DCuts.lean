import IU1643DLevels

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

variable {D : Book} {M : Set V} {G : Set P}
variable {α : Type} [LinearOrder α]

def prefixMap (x : α) : Set.Iio x ↪ V :=
  (⟨Subtype.val,Subtype.val_injective⟩ : Set.Iio x ↪ α).trans (encode α)

def segment (x : α) := ZFSet.range (prefixMap x)
def cuts (α : Type) [LinearOrder α] := graph (encode α) segment
def sorted (α : Type) [LinearOrder α] :=
  ZFSet.range fun p : {t : α × α // t.1 < t.2} =>
    ZFSet.pair (encode α p.val.1) (encode α p.val.2)

theorem at_sorted (x y : α) :
    ZFSet.pair (encode α x) (encode α y) ∈ sorted α ↔ x < y := by
  simp only [sorted,ZFSet.mem_range,ZFSet.pair_inj,(encode α).injective.eq_iff]
  constructor
  · rintro ⟨⟨⟨a,b⟩,h⟩,u,v⟩
    change a = x at u
    change b = y at v
    subst x y
    exact h
  · exact fun h => ⟨⟨(x,y),h⟩,rfl,rfl⟩

theorem in_segment (x y : α) : encode α x ∈ segment y ↔ x < y := by
  rw [segment,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨z,h⟩,e⟩
    exact (encode α).injective (show encode α z = encode α x from e) ▸ h
  · exact fun h => ⟨⟨x,h⟩,rfl⟩

def nodeOrd (M : Set V) (α : Type) [LinearOrder α] := πM M (sorted α)
def orderedBy (X O : V) (x y : ↥X) := ZFSet.pair x.val y.val ∈ O

theorem collapsed_order (g : Ground D M G) {x y : α}
    (hx : encode α x ∈ M) (hy : encode α y ∈ M) :
    ZFSet.pair (node M (encode α) x) (node M (encode α) y) ∈ nodeOrd M α ↔ x < y := by
  unfold node nodeOrd
  rw [← π_pair g hx hy,π_mem g (pair_in g hx hy),at_sorted]

theorem wellordered (g : Ground D M G) (α : Type) [LinearOrder α] [WellFoundedLT α] :
    IsWellOrder ↥(sizeAt M α) (orderedBy (sizeAt M α) (nodeOrd M α)) := by
  have h (u : ↥(sizeAt M α)) := lift_axis (i := encode α) u.property
  choose f hf using h
  have inj : Function.Injective f := by
    intro u v e
    apply Subtype.ext
    rw [← (hf u).2,← (hf v).2,e]
  let b : orderedBy (sizeAt M α) (nodeOrd M α) ↪r ((· < ·) : α → α → Prop) :=
    ⟨⟨f,inj⟩,by
      intro u v
      change f u < f v ↔ ZFSet.pair u.val v.val ∈ nodeOrd M α
      rw [← (hf u).2,← (hf v).2]
      exact (collapsed_order g (hf u).1 (hf v).1).symm⟩
  exact b.isWellOrder

/-- Each strict initial segment in this wellorder embeds into a member
of the specified lower levels, with the segment and map both in W. -/
def SmallCuts (W X : V) (allowed : V → Prop) :=
  ∃ O ∈ W, IsWellOrder ↥X (orderedBy X O) ∧ ∀ y ∈ X, ∃ T ∈ W,
    (∀ z, z ∈ T ↔ z ∈ X ∧ ZFSet.pair z y ∈ O) ∧
    ∃ q ∈ W, allowed q ∧ EmbedsIn W T q

variable [WellFoundedLT α]

theorem cuts_in (g : Ground D M G) {W : V} (incl : world g ⊆ W) (d : Domains M)
    (ho : sorted α ∈ M) (hc : cuts α ∈ M) (p : V → Prop)
    (sm : ∀ x : α, ∃ n, p (lower M n) ∧ #(Set.Iio x) ≤ #(L n)) :
    SmallCuts W (sizeAt M α) p := by
  refine ⟨_,incl (π_world g ho),wellordered g α,?_⟩
  intro v hv
  obtain ⟨x,hx,rfl⟩ := lift_axis hv
  have h : segment x ∈ M := lookup_closed g (i := encode α) (f := segment) hc hx
  obtain ⟨n,pn,e⟩ := sm x
  refine ⟨_,incl (π_world g h),?_,_,incl (π_world g (d.lower n)),pn,embeds_in g incl h
    (d.lower n) ((carrier_card (prefixMap x)).le.trans
      (e.trans (carrier_card (encode (L n))).ge))⟩
  intro z
  constructor
  · intro hz
    obtain ⟨u,hu,e,rfl⟩ := (mem_π ..).mp hz
    obtain ⟨⟨y,hy⟩,rfl⟩ := ZFSet.mem_range.mp e
    exact ⟨node_axis (i := encode α) (x := y) hu,(collapsed_order g hu hx).mpr hy⟩
  · rintro ⟨hz,e⟩
    obtain ⟨y,hy,rfl⟩ := lift_axis hz
    exact (π_mem g hy _).mpr ((in_segment ..).mpr ((collapsed_order g hy hx).mp e))

theorem small_interval {k : Cardinal.{0}} (x : Label k) : #(Set.Iio x) < # (Label k) :=
  Cardinal.mk_Iio_lt x (by rw [label_card]; exact (Ordinal.type_toType _).symm)

end
end InvariantsUniversality.FixedMoving.Decoder
