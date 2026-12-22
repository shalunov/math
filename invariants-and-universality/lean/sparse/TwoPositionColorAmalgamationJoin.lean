module
public import TwoPositionColorAmalgamation
public import TwoPositionLocalColorCatalog

@[expose] public section
open scoped Cardinal
universe u

namespace IU.Root.TwoPosition.ColorAmalgamation
open ColorReadout

theorem hasCatalog_of_localNumber (α : Ordinal.{u}) (t : Cardinal.{u})
    (ht : (2 : Cardinal.{u}) ^ (α.card + ℵ₀) ≤ t) (htκ : t < ℵ_ α)
    (hs : StrongReflection.localNumber t = 1)
    {Γ : Type u} (hΓ : Cardinal.mk Γ ≤ α.card + ℵ₀)
    (b : Γ → Cardinal.{u}) (hb : ∀ γ, ℵ₀ ≤ b γ) (hbκ : ∀ γ, b γ < ℵ_ α) :
    Colored.HasCatalog Γ (ℵ_ α) t b := by
  obtain ⟨H,lab,A,hcard,hcover⟩ := LocalColorCatalog.colored_catalog_from_s_eq_one α t ht htκ hs hΓ b hb hbκ
  let I := LocatedMarkers H.graph lab (α.card + ℵ₀) b
  let M (p : I) := atPlacement H.graph lab b A.bound p

  let G₀ (p : I) : Colored Γ := ⟨Visible (M p),colored (M p),restored (M p),color (M p)⟩
  let S (p : I) : Set (G₀ p).verts := {x | (G₀ p).label x < ℵ_ α}
  let G (p : I) : Colored Γ := (G₀ p).restrict (S p)
  refine ⟨I,G,hcard,?_,?_⟩
  · intro p
    refine ⟨(Cardinal.mk_subtype_le _).trans (candidate_size H.graph lab b A.bound A.size p),
      fun x => ⟨?_,x.property⟩,fun γ => ?_⟩
    · exact (Cardinal.mk_le_of_injective ((Colored.restrictEmb (G₀ p) (S p)).graph.mapNeighborSet x).injective).trans
        (restored_bounds_actual (M p) x.val)
    · exact (Cardinal.mk_le_of_injective (f := fun x : {x : (G p).verts // (G p).color x = γ} =>
        (⟨x.val.val,x.property⟩ : {x : (G₀ p).verts // (G₀ p).color x = γ}))
        (fun _ _ h => Subtype.ext (Subtype.ext
          (congrArg (fun x : {x : (G₀ p).verts // (G₀ p).color x = γ} => x.val) h)))).trans
        (actual_color_size (M p) γ)
  · intro K hK
    obtain ⟨p,g,hg⟩ := hcover K.verts K.graph K.label K.color hK.1
      (fun x => (hK.2.1 x).1) (fun x => (hK.2.1 x).2) hK.2.2

    let g' : K.graph ↪g (G p).graph :=
      ⟨⟨fun x => ⟨g x,((hg x).1).trans_lt (hK.2.1 x).2⟩,
        fun _ _ h => g.injective (congrArg Subtype.val h)⟩,g.map_adj_iff⟩
    exact ⟨p,⟨⟨g',fun x => (hg x).1,fun x => (hg x).2⟩⟩⟩

/-- Edition VIII, Lemma 17.5.3 (`uni:val:caps`). All labels remain strict
below `ℵ_ α`, and the single host obeys the literal `min t (b γ)` caps. -/
theorem uni_val_caps (α : Ordinal.{u}) {a : Cardinal.{u}}
    (ha : (2 : Cardinal.{u}) ^ (α.card + ℵ₀) < a)
    (hlocal : ∀ t : Cardinal.{u}, a ≤ t → t < ℵ_ α → StrongReflection.localNumber t = 1)
    {Γ : Type u} (hΓ : Cardinal.mk Γ ≤ α.card + ℵ₀)
    (b : Γ → Cardinal.{u}) (hb : ∀ γ, a ≤ b γ) (hbκ : ∀ γ, b γ < ℵ_ α)
    (t : Cardinal.{u}) (ht : a ≤ t) (htκ : t < ℵ_ α) :
    ∃ H : Colored Γ, H.Universal (ℵ_ α) t (fun γ => min t (b γ)) := by
  have hχ : α.card + ℵ₀ ≤ a := ((Cardinal.cantor (α.card + ℵ₀)).trans ha).le
  have hb' : ℵ₀ ≤ a := (le_add_self : ℵ₀ ≤ α.card + ℵ₀).trans hχ
  obtain ⟨H,hH,hUniv⟩ := Colored.promote_catalog α hb' (le_self_add.trans hχ) (hΓ.trans hχ) b hb
    (fun r hr hrκ => hasCatalog_of_localNumber α r (ha.le.trans hr) hrκ (hlocal r hr hrκ)
      hΓ b (fun γ => hb'.trans (hb γ)) hbκ) t ht htκ
  exact ⟨H,⟨hH.1,hH.2.1,fun γ => le_min ((Cardinal.mk_subtype_le _).trans hH.1) (hH.2.2 γ)⟩,
    fun G hG => hUniv G (⟨hG.1,hG.2.1,fun γ => (hG.2.2 γ).trans (min_le_right _ _)⟩)⟩

#print axioms uni_val_caps

end IU.Root.TwoPosition.ColorAmalgamation

