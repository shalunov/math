import IU1772ProfilesTier
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Compat
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Joint (P : InternalForcing M) (x y : ZFSet.{u}) :=
  ∃ r ∈ P.carrier, pair r x ∈ P.orderCode ∧ pair r y ∈ P.orderCode

theorem matched (v : Tier M e t n b g)
    (r : ∀ x ∈ a, x ∈ b → ∀ y ∈ t, pair x y ∈ f ↔ pair x y ∈ g) :
    Lock (a ∪ b) (f ∪ g) a f := by
  have h (x) (l : x ∈ a) (y) (k : pair x y ∈ f ∪ g) : pair x y ∈ f := by
    rcases mem_union.mp k with p|p
    · exact p
    obtain ⟨u,w⟩ := pair_mem_prod.mp (v.2.1 p)
    exact (r _ l u _ w).mpr p
  exact ⟨fun _ l => mem_union.mpr (.inl l),fun _ l => mem_union.mpr (.inl l),
    fun _ u _ w _ _ => ⟨fun ⟨i,j⟩ => ⟨h _ u _ i,h _ w _ j⟩,
      fun ⟨i,j⟩ => ⟨mem_union.mpr (.inl i),mem_union.mpr (.inl j)⟩⟩⟩

theorem both_locks (u : Tier M e t n a f) (v : Tier M e t n b g)
    (r : ∀ x ∈ a, x ∈ b → ∀ y ∈ t, pair x y ∈ f ↔ pair x y ∈ g) :
    Lock (a ∪ b) (f ∪ g) a f ∧ Lock (a ∪ b) (f ∪ g) b g := by
  refine ⟨matched v r,?_⟩
  have flip (a b : ZFSet.{u}) : a ∪ b = b ∪ a := ZFSet.ext fun _ => mem_union.trans (or_comm.trans mem_union.symm)
  rw [flip a b,flip f g]
  exact matched u (fun x m l y h => (r x l m y h).symm)

variable {a' b' f' g' : ZFSet.{u}}

theorem merge (W : Space M) (c : Capacity M n t e)
    (u : Prep M n t e (pack a f b g)) (v : Prep M n t e (pack a' f' b' g'))
    (r : ∀ x ∈ a, x ∈ a' → ∀ y ∈ t, pair x y ∈ f ↔ pair x y ∈ f')
    (s : ∀ x ∈ b, x ∈ b' → ∀ y ∈ t, pair x y ∈ g ↔ pair x y ∈ g') :
    ∃ z, Prep M n t e z ∧ Stronger M z (pack a f b g) ∧ Stronger M z (pack a' f' b' g') := by
  obtain ⟨am,fm,bm,gm,k,l,d⟩ := rows_iff.mp u
  obtain ⟨am',fm',bm',gm',k',l',d'⟩ := rows_iff.mp v
  have w := both_locks k k' r
  have q := both_locks l l' s
  have ha := W.union am am'
  have hf := W.union fm fm'
  have hb := W.union bm bm'
  have hg := W.union gm gm'
  refine ⟨pack (a ∪ a') (f ∪ f') (b ∪ b') (g ∪ g'),rows_iff.mpr
    ⟨ha,hf,hb,hg,tier_union W c.lower.tm c.upper.reg am am' k k',
      tier_union W c.lower.idx.1 c.lower.reg bm bm' l l',?_⟩,
    rows_iff.mpr ⟨ha,hf,hb,hg,rows_iff.mpr ⟨am,fm,bm,gm,w.1,q.1⟩⟩,
    rows_iff.mpr ⟨ha,hf,hb,hg,rows_iff.mpr ⟨am',fm',bm',gm',w.2,q.2⟩⟩⟩
  exact fun _ m => mem_union.mpr ((mem_union.mp m).imp (fun k => d k) (fun k => d' k))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compat
end
