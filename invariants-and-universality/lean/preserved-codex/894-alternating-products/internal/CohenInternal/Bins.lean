import CohenInternal.Samples
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading
open Representation (indexed)

theorem cylinder_majority (w : N M) : Majority w (fun _ => True) := by
  refine ⟨lo w,onBlock universeSet (sample w) (lo w),blockR (univR M) _ _,
    blockL (univL _) _ (refl _),fun _ v => ⟨(sample_mem w).transfer v.1,trivial⟩,?_⟩
  have u : size (onBlock universeSet (sample w) (lo w)) (lo w) = 1 := by
    apply Card.value
    apply Card.one (a:=Cyl (sample w) (lo w))
    intro y
    constructor
    · rintro ⟨x,rfl,b,_⟩
      exact (cyl_eq b).symm
    rintro rfl
    exact ⟨_,rfl,fun _ _ => rfl,trivial⟩
  rw [u,stretch_s]
  exact llt (refl _) (by
    have h := pow_pos (lo w)
    have v := monoR (pow (lo w)) (Sle.mpr h)
    rw [ps,p0] at v
    exact Sle.mp v)

theorem Relative99.witness (v : Relative99 P₁ w) : ∃ r, P₁ r := by
  obtain ⟨r,_,h⟩ := (cylinder_majority w).meets v.many
  exact ⟨r,h⟩

theorem Fiber.unique (v : Fiber p B X G) (u : Fiber p B Y G) : X = Y := by
  have h : graph X = graph Y := v.symm.trans u
  apply Real.by_bit
  intro i
  apply (graph_pair X i (bit Y i)).mp
  rw [h]
  exact (graph_pair _ _ _).mpr rfl

theorem equal_prefix (v : Cyl X m = Cyl Y m) (h : k ≤ m) : Agree X Y k := by
  have t := own Y m
  rw [← v] at t
  exact (agreeCyl t).mono h

theorem join_prefix {X₁ X₂ Y₁ Y₂ : Real M} (h : Agree X₁ Y₁ k) (t : Agree X₂ Y₂ k) :
    Agree (join X₁ X₂) (join Y₁ Y₂) k := by
  intro i v
  obtain ⟨j,rfl|rfl⟩ := parity i
  · exact (join_spec _ _ j).1.trans ((h j (llt (leP _ _) v)).trans (join_spec _ _ j).1.symm)
  exact (join_spec _ _ j).2.trans
    ((t j (llt (leP j j) (IU823FO.trans (next _) v))).trans (join_spec _ _ j).2.symm)

theorem Samples.separated {V : M.obj} (v : Samples p B w P₁ n k T V)
    (l : i < j) (y : j < n) (g : k ≤ m) :
    Cyl (atTime M V j) m ≠ Cyl (atTime M V i) m :=
  fun t => v.2 i j l y (equal_prefix t g)

theorem cat_bins (ad : AD M) {r d : Op M}
    (h : Typical w (CatEscape A n e r d j T)) (N₀ : N M) :
    ∃ k H Z, (∀ i, i < N₀ → InCyl (atTime M H i) w ∧ CatEscape A n e r d j T (atTime M H i) ∧
      ∀ V S, Output (lo e) (join (bank A T n n) (atTime M H i)) V →
        Output (hi e) (join (bank A T n n) (atTime M H i)) S →
        atTime M Z i = join V S) ∧
      ∀ a b, a < b → b < N₀ → ∀ m, k ≤ m →
        Cyl (atTime M Z b) m ≠ Cyl (atTime M Z a) m := by
  obtain ⟨p,z⟩ := stitch (indexed (lo e)) (indexed (hi e))
  have u : Region M (CatEscape A n e r d j T) :=
    fun g => cat_escape_region _ _ _ _ _ _ (V.const _) g
  have f : ∀ g, CatEscape A n e r d j T g →
      ∃ X, Fiber p (bank A T n n) X g ∧ ¬TLe X (bank A T n n) := by
    rintro g ⟨⟨V,S,v,s,_,a⟩,_⟩
    exact ⟨_,z _ _ _ v s,a⟩
  obtain ⟨k,H,Z,v⟩ := samples_exist ad u h f N₀
  refine ⟨k,H,Z,fun i b => ?_,fun _ _ l y _ g => v.separated l y g⟩
  obtain ⟨x,y,o⟩ := v.1 _ b
  exact ⟨x,y,fun V S a c => o.unique (z _ _ _ a c)⟩

end CohenWords.Internal
