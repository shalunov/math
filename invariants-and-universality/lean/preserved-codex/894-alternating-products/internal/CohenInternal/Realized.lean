import CohenInternal.Bins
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

open Representation (indexed)

/-- At a fixed localized earlier tuple the category lottery has N
distinct requests at every sufficiently fine depth. -/
theorem cat_requests (ad : AD M) {r d : Op M}
    (h : Typical w (CatEscape A n e r d j T)) (N₀ : N M) :
    ∃ k H, (∀ i, i < N₀ → InCyl (atTime M H i) w ∧ CatEscape A n e r d j T (atTime M H i)) ∧
      ∀ a b, a < b → b < N₀ → ∀ m, k ≤ m → ∀ V S V' S',
        Output (lo e) (join (bank A T n n) (atTime M H a)) V →
        Output (hi e) (join (bank A T n n) (atTime M H a)) S →
        Output (lo e) (join (bank A T n n) (atTime M H b)) V' →
        Output (hi e) (join (bank A T n n) (atTime M H b)) S' →
        ¬ (Cyl V m = Cyl V' m ∧ Cyl S m = Cyl S' m) := by
  obtain ⟨k,H,Z,v,f⟩ := cat_bins ad h N₀
  refine ⟨k,H,fun i l => ⟨(v i l).1,(v i l).2.1⟩,?_⟩
  rintro a b l u m y V S X Y r t p q ⟨x,z⟩
  apply f a b l u m y
  rw [(v b u).2.2 _ _ p q,(v a (IU823FO.trans l u)).2.2 _ _ r t]
  exact cyl_eq (join_prefix (equal_prefix x.symm (refl _)) (equal_prefix z.symm (refl _)))

/-- N realized target values and their own large final sections. The
target program is fixed independently of the final fair tape. -/
theorem mix_bins (ad : AD M) {r d : Op M}
    (h : Typical w (fun g => Relative99 (MixEscape A n e r d j T g) i)) (N₀ : N M) :
    ∃ k H Z, (∀ a, a < N₀ →
      InCyl (atTime M H a) w ∧ Relative99 (MixEscape A n e r d j T (atTime M H a)) i ∧
      Output (lo e) (join (bank A T n n) (atTime M H a)) (atTime M Z a) ∧
      ¬TLe (atTime M Z a) (bank A T n n)) ∧
      ∀ a b, a < b → b < N₀ → ∀ m, k ≤ m →
        Cyl (atTime M Z b) m ≠ Cyl (atTime M Z a) m := by
  let F := fun g => Relative99 (MixEscape A n e r d j T g) i
  have u : Region M F := by
    intro Γ C G g
    apply relativeD (Num.const i)
    exact mix_escape_region _ _ _ _ _ _ (V.const T) g.up.up.up (RV.view (V.last _))
  have f : ∀ g, F g →
      ∃ X, Fiber (indexed (lo e)) (bank A T n n) X g ∧ ¬TLe X (bank A T n n) := by
    intro g v
    obtain ⟨_,⟨Z,_,_,c,a,_⟩,_⟩ := Relative99.witness v
    exact ⟨_,c,a⟩
  obtain ⟨k,H,Z,v⟩ := samples_exist ad u h f N₀
  refine ⟨k,H,Z,fun a b => ?_,fun _ _ l y _ g => v.separated l y g⟩
  obtain ⟨x,y,o⟩ := v.1 _ b
  obtain ⟨_,t,z⟩ := f _ y
  exact ⟨x,y,o,(o.unique t).symm ▸ z⟩

end CohenWords.Internal
