import MBV.FilBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "I" => CardTail ρ k true
local notation "L" => ordLabel ρ.ord
variable {l : Levels ρ} {X Y E : Name (PosetRO P)} {c : PosetRO P}
  {H : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}

/-- The matrix of the specified receiving name is fixed. Read the
specified embedding itself, including at every possible root image. -/
def FilteredRead (l : Levels ρ) (k : Cardinal.{u}) (hr : ℵ₀ ≤ ρ)
    (H : BooleanSimpleGraph B V) (c : B) (X Y E : N) : Prop :=
  let f := fun x v => assignedPairRead L E x (check (L v))
  ∃ G : BooleanSimpleGraph B V, Capped l G ∧ c ≤ beq X (G.readGraph L) ∧
    (∀ x y, G.bit x y = c ⊓ mem (pair (check (L x)) (check (L y))) X) ∧
    Nonempty (GuestFilter G k hr) ∧ ValMapAt c G H f ∧
    ∀ x v, let d := c ⊓ f x v
           NameReverseNeighbors L d X Y x v ∧ ReverseNeighbors d H G v x ∧
             (∀ T : Type u, d ⊓ upperDegree (G.bit x) T = d ⊓ upperDegree (H.bit v) T) ∧
             ∀ r, d ⊓ degreePart (G.bit x) r = d ⊓ degreePart (H.bit v) r

theorem ValEmbeddingAt.read_filtered (h : ValEmbeddingAt L c X Y E)
    (hX : CapName l X c)
    (hH : ∀ v w, H.bit v w = mem (pair (check (L v)) (check (L w))) Y)
    (hr : ρ.IsSingular) (hi : ℵ₀ ≤ k) (hk : k < ρ) (hs : ∃ a, k = succ a) :
    FilteredRead l k hr.aleph0_le H c X Y E := by
  obtain ⟨G,cap,eq,edges,F,_⟩ := hX.filtration hr hi hk hs
  have actual := ValEmbeddingAt.to_map_on (G := G) (H := H) (ordLabel_inj _)
    (fun x y => by rw [edges,inf_left_idem]) (fun x y => by rw [hH]) h
  exact ⟨G,cap,eq,edges,⟨F⟩,actual,fun x v =>
    ⟨h.2 x v,actual.1.forward_star x v,actual.equal_bounds x v,actual.equal_degree x v⟩⟩

/-- One ambient matrix for all guests on all contexts. The last clause
can also be applied to the particular embedding chosen by AssignedReceiver. -/
def FilteredReceiver (l : Levels ρ) (k : Cardinal.{u}) (hr : ℵ₀ ≤ ρ) (Y : N) : Prop :=
  ∃ H : BooleanSimpleGraph B V, Capped l H ∧
    (∀ v w, H.bit v w = mem (pair (check (L v)) (check (L w))) Y) ∧
    ∀ c (X : N), CapName l X c →
      (∃ E, ValEmbeddingAt L c X Y E) ∧
      ∀ E, ValEmbeddingAt L c X Y E → FilteredRead l k hr H c X Y E

theorem ValReceiver.filtered (hy : ValReceiver l Y)
    (hr : ρ.IsSingular) (hi : ℵ₀ ≤ k) (hk : k < ρ) (hs : ∃ a, k = succ a) :
    FilteredReceiver l k hr.aleph0_le Y := by
  obtain ⟨H,hH,_,edges⟩ := hy.1.normalized
  simp only [top_inf_eq] at edges
  exact ⟨H,hH,edges,fun c X hX => ⟨hy.2 c X hX,fun _ h =>
    h.read_filtered hX edges hr hi hk hs⟩⟩

#print FilteredRead
#print axioms ValEmbeddingAt.read_filtered
#print axioms ValReceiver.filtered
end MixedBV
end
