import MBV.FilFinish
import MBV.FilPlain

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
local notation "S" => DeltaCount.Stage

theorem ValEmbeddingAt.restrict_piece {W : Type u} {lab : W → PSet.{u}}
    {c d : B} {X Y E : N} (h : ValEmbeddingAt lab c X Y E) (hd : d ≤ c) :
    ValEmbeddingAt lab d X Y E := by
  refine ⟨h.1.shrink hd,?_⟩
  intro x v
  obtain ⟨R,dom,total,sub,inj,single⟩ := h.2 x v
  have le := inf_le_inf hd (le_refl (assignedPairRead lab E x (check (lab v))))
  exact ⟨R,le.trans dom,fun y => (inf_le_inf le le_rfl).trans (total y),
    fun y z => (inf_le_inf le le_rfl).trans (sub y z),
    fun y z ne a b => (inf_le_inf (inf_le_inf le le_rfl) le_rfl).trans (inj y z ne a b),
    fun y a b => (inf_le_inf (inf_le_inf le le_rfl) le_rfl).trans (single y a b)⟩

def ValReceiver (l : Levels ρ) (Y : N) : Prop :=
  CapName l Y ⊤ ∧ ∀ c (X : N), CapName l X c → ∃ E, ValEmbeddingAt L c X Y E

/-- One embedding of the test guest works already at top. Later
refinements only decide its root image and read the simultaneous charts.
The same E, Y and v occur in the assignment and both neighborhood tests. -/
def AssignedReceiver (l : Levels ρ) (k : Cardinal.{u}) (Y : N) : Prop :=
  let T := CardTail ρ k true
  ∃ D : V → T → N, (∀ v i, GraphAt (ordLabel (entry i).ord) ⊤ (D v i)) ∧
    ∃ e : ∀ i t : T, entry i < entry t → S (entry t) → S (entry i) → S (entry t) → B,
    (∀ i t h, AddressBank (e i t h)) ∧
    ∀ (c : B) (U : T → N), (∀ i, GraphAt (ordLabel (entry i).ord) c (U i)) →
      ∃ X E : N, CapName l X ⊤ ∧ ValEmbeddingAt L ⊤ X Y E ∧ ∃ root : V,
        ∀ p : P, condition p ≤ c →
        ∃ q ≤ p, ∃ v : V, condition q ≤ assignedPairRead L E root (check (L v)) ∧
          NameReverseNeighbors L (condition q) X Y root v ∧
          ∃ g : T → N, ∀ t,
            EmbeddingAt (ordLabel (entry t).ord) (condition q) (U t) (D v t) (g t) ∧
            ∃ f : S (entry t) → S (entry t) → B, Functional f ∧
            (∀ w y, condition q ⊓ f w y =
              condition q ⊓ assignedPairRead (ordLabel (entry t).ord) (g t) w
                (check (ordLabel (entry t).ord y))) ∧
            ∀ (i : T) (h : entry i < entry t) (m : S (entry i) → S (entry t) → B),
              Functional m →
                AddressRead (condition q) (U t) (D v t) (g t) (e i t h) f m

theorem ValReceiver.assigned {l : Levels ρ} {Y : N} (hy : ValReceiver l Y)
    (hr : ρ.IsSingular) {α : Ordinal.{u}} (he : ℵ_ α = ρ) (hk : α.card + ℵ₀ < k)
    (hρ : k < ρ) (mt : MenuTail P ρ (α.card + ℵ₀) k) :
    AssignedReceiver l k Y := by
  obtain ⟨D,hD,e,bank,read⟩ := named_tail_image_read hr l he hk hρ mt (fun _ : PUnit.{u+1} => Y)
  refine ⟨fun v => D (PUnit.unit,v),fun v => hD (PUnit.unit,v),e,bank,?_⟩
  intro c U hU
  obtain ⟨X,hX,root,test⟩ := read c U hU
  obtain ⟨E,hE⟩ := hy.2 ⊤ X hX
  refine ⟨X,E,hX,hE,root,?_⟩
  intro p hp
  obtain ⟨q,hq,v,hv,hg⟩ := test PUnit.unit p hp (hy.1.restrict le_top).1 E
    (hE.restrict_piece le_top)
  have reverse := (hE.restrict_piece (show condition q ≤ ⊤ from le_top)).2 root v
  rw [inf_eq_left.mpr hv] at reverse
  exact ⟨q,hq,v,hv,reverse,hg⟩

/-- Choose an actual universal name in every late coordinate. The cut
may be enlarged beyond both the exponent threshold and all selected failures. -/
theorem late_receivers {κ : Cardinal.{u}} {A : GroundScale κ 0} {s : Set (Index κ)}
    {d : ∀ i, Factor (A.ν i)} (full : FullGraphs A s d) (hr : ρ.IsSingular)
    (no : ¬BadCofinal A s ρ) {α : Ordinal.{u}} (he : ℵ_ α = ρ) (hθ : α.card + ℵ₀ < ρ)
    (tf : TailFunctions (ProductOrder d)) (hp : RegularProtection (ProductOrder d)) :
    ∃ b < ρ, α.card + ℵ₀ < b ∧ (∃ t, b = succ t) ∧
      MenuTail (ProductOrder d) ρ (α.card + ℵ₀) b ∧
      ∀ i : CardTail ρ b true, ∃ Y : Name (PosetRO (ProductOrder d)),
        UniversalName (ordLabel (entry i).ord) Y := by
  obtain ⟨t,ht,lo,mt⟩ := tf.menu_tail hp hr he hθ
  unfold BadCofinal at no
  push Not at no
  obtain ⟨a,ha,avoid⟩ := no
  let b := succ (max a t)
  have hb : b < ρ := hr.isSuccLimit.succ_lt (max_lt ha ht)
  refine ⟨b,hb,lo.trans_lt ((le_max_right _ _).trans_lt (lt_succ _)),⟨_,rfl⟩,
    fun z hz => mt z ((succ_le_succ (le_max_right _ _)).trans hz),?_⟩
  intro i
  refine (full.2 (entry i) (aleph0_le_aleph _) ?_).2
  intro j hj e
  have h : a < entry i := (le_max_left _ _).trans_lt ((lt_succ _).trans_le i.property.1)
  exact i.property.2.1.not_ge ((avoid j hj (h.trans_eq e.symm)).trans e.le)

#print axioms ValEmbeddingAt.restrict_piece
#print axioms ValReceiver.assigned
#print axioms late_receivers
end MixedBV
end
