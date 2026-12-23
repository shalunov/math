module
public import Ch17ExactMenuTheorem
public import SmallCoverMenus

@[expose] public section
open scoped Classical Cardinal
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar
open OrdinaryBlocks MenuNormalization ForestMenus
noncomputable section

def sizePalette (m : Cardinal.{u}) (h₂ : 2 ≤ m) : Palette.{u} where
  allowed V _ := Cardinal.mk V ≤ m
  invariant e := (Cardinal.mk_congr e.toEquiv) ▸ Iff.rfl
  bridges := fun _ h => h.trans h₂

variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}

theorem shape_of_blocks {m : Cardinal.{u}} (h₂ : 2 ≤ m)
    (h : ∀ K, IsMaximalBlock G K → Cardinal.mk K.support ≤ m) :
    Shape G (sizePalette m h₂) m := by
  intro K hK
  have hs := h K hK
  refine ⟨hs,fun _ => hs,fun x _ => ⟨hs.trans (le_max_left _ _),?_⟩⟩
  have hv : valency K x ≤ m := (Cardinal.mk_le_mk_of_subset
    (fun _ (hy : K.Adj _ _) => hy.right_mem_support)).trans hs
  exact fun hd => hv.trans_lt hd

theorem blocks_of_shape {m : Cardinal.{u}} {h₂ : 2 ≤ m} (h : Shape G (sizePalette m h₂) m) :
    ∀ K, IsMaximalBlock G K → Cardinal.mk K.support ≤ m :=
  fun K hK => (h K hK).1

/-- A nonempty, connected, full-star image is a whole ambient component. -/
def connectedFullComponent (f : G ↪g H) (hG : G.Preconnected) (r : V)
    (hFull : ∀ x, FillsStar G H f x) : G ≃g (H.connectedComponentMk (f r)).toSimpleGraph := by
  let i (x : V) : (H.connectedComponentMk (f r)).supp :=
    ⟨f x,ConnectedComponent.eq.mpr ((hG x r).map f.toHom)⟩
  have hi : Function.Injective i := fun _ _ h => f.injective (congrArg Subtype.val h)
  have hf {a y : W} (p : H.Walk a y) : a ∈ Set.range f → y ∈ Set.range f := by
    induction p with
    | nil => exact id
    | @cons a b c e p ih =>
      rintro ⟨x,rfl⟩
      obtain ⟨z,_,hz⟩ := (hFull x).symm ▸ (show b ∈ H.neighborSet (f x) from e)
      exact ih ⟨z,hz⟩
  have hs : Function.Surjective i := by
    intro y
    have hh := ConnectedComponent.eq.mp (show H.connectedComponentMk y.val = H.connectedComponentMk (f r) from y.property)
    obtain ⟨p⟩ := hh.symm
    obtain ⟨x,hx⟩ := hf p ⟨r,rfl⟩
    exact ⟨x,Subtype.ext hx⟩
  exact ⟨Equiv.ofBijective i ⟨hi,hs⟩,f.map_rel_iff⟩

section Catalogues
open ForestHost
variable {T : Type u} {m κ : Cardinal.{u}}

structure TreeFamily (T : Type u) (m : Cardinal.{u}) where
  V : T → Type u
  tree : ∀ t, SimpleGraph (V t)
  r : ∀ t, V t
  conn : ∀ t, (tree t).Preconnected
  forest : ∀ t, CycleFree (tree t)
  cap : ∀ t, Cardinal.mk (V t) ≤ m
  distinct : ∀ {s t}, Nonempty (tree s ≃g tree t) → s = t

variable (C : TreeFamily T m)
variable (S : SmallSubset T κ)

abbrev Tex := sigmaGraph (fun t : S.val => C.tree t.val)

theorem sum_size (hκ : ℵ₀ ≤ κ) (hm : m ≤ κ) : Cardinal.mk (Σ t : S.val, C.V t.val) ≤ κ :=
  PacketTheorem.sigma_card_le hκ S.property fun t => (C.cap t.val).trans hm

def familyGuest (hκ : ℵ₀ ≤ κ) (hm : m < κ) (h₂ : 2 ≤ m) :
    Guest (sizePalette m h₂) m κ := by
  let F := Tex C S
  let hb := sum_size C S hκ hm.le
  let e := GraphCode.normalIso F hb
  refine ⟨⟨GraphCode.ofGraph F hb,fun x => (valency_iso e.symm x).trans_lt ?_⟩,?_⟩
  · obtain ⟨t,v⟩ := e.symm x
    exact (sigmaGraphIn_valency (fun t : S.val => C.tree t.val) t v).symm.trans_lt
      (((Cardinal.mk_subtype_le _).trans (C.cap t.val)).trans_lt hm)
  · apply shape_of_blocks h₂
    intro K hK
    have hF : CycleFree (GraphCode.ofGraph F hb).graph :=
      induced_cycleFree (sigma_cycleFree _ (fun i : S.val => C.forest i.val)) e.symm.toEmbedding
    exact (forest_nonsep_small hF hK.1 hK.2.1).trans h₂

def hostTypes {W : Type u} (H : SimpleGraph W) : Set T :=
  { t | ∃ i : H.ConnectedComponent, Nonempty (C.tree t ≃g i.toSimpleGraph) }

theorem hostTypes_cap (H : SimpleGraph W) : Cardinal.mk (hostTypes C H) ≤ Cardinal.mk W := by
  let f (t : hostTypes C H) : H.ConnectedComponent := t.property.choose
  have hf (t : hostTypes C H) : Nonempty (C.tree t.val ≃g (f t).toSimpleGraph) :=
    t.property.choose_spec
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact C.distinct ⟨(hf a).some.trans (((congrArg (fun x : H.ConnectedComponent =>
      Nonempty (C.tree b.val ≃g x.toSimpleGraph)) h).symm ▸ hf b).some).symm⟩
  exact (Cardinal.mk_le_of_injective hi).trans (component_size H)

def readHostTypes (H : GraphCode κ) : SmallSubset T κ :=
  ⟨hostTypes C H.graph,(hostTypes_cap C H.graph).trans H.cardVertsLe⟩

theorem guest_sub_hostTypes (hκ : ℵ₀ ≤ κ) (hm : m < κ) (h₂ : 2 ≤ m) (H : GraphCode κ)
    (h : MenuEmb (familyGuest C S hκ hm h₂).val.val.graph H.graph m) :
    S.val ⊆ (readHostTypes C H).val := by
  rintro t ht
  obtain ⟨f,_,_,hFull,_⟩ := h
  let ix : S.val := ⟨t,ht⟩
  let A (i : S.val) := C.tree i.val
  let j : C.tree t ↪g Tex C S := sigmaGraphIn A ix
  let e := GraphCode.normalIso (Tex C S) (sum_size C S hκ hm.le)
  let ff := f.comp (e.toEmbedding.comp j)
  have hd (x : C.V t) : valency (familyGuest C S hκ hm h₂).val.val.graph (e (j x)) ≤ m := by
    have hh := valency_iso e (j x)
    exact hh.symm.trans_le ((sigmaGraphIn_valency A ix x).symm.trans_le
      ((Cardinal.mk_subtype_le _).trans (C.cap t)))
  have hs (x : C.V t) : FillsStar (C.tree t) H.graph ff x := by
    have hJ : FillsStar (C.tree t) (Tex C S) j x := sigmaGraphIn_star A ix x
    have hE := PacketTheorem.iso_whole_star e (j x)
    have hf := hFull _ (hd x)
    unfold FillsStar at hJ hE hf ⊢
    calc
      ff '' (C.tree t).neighborSet x = f '' (e '' (j '' (C.tree t).neighborSet x)) := by
        exact (Set.image_image f (fun w => e (j w)) _).symm.trans
          (congrArg (Set.image f) (Set.image_image e j _).symm)
      _ = _ := ((congrArg (Set.image f ∘ Set.image e) hJ).trans (congrArg (Set.image f) hE)).trans hf
  exact ⟨H.graph.connectedComponentMk (ff (C.r t)),⟨connectedFullComponent ff (C.conn t) (C.r t) hs⟩⟩

include C in
theorem catalog_lower (hκ : ℵ₀ ≤ κ) (hm : m < κ) (h₂ : 2 ≤ m) (q : Cardinal.{u})
    (h : MenuArbitraryCover (sizePalette m h₂) m κ q) : GlobalSubsetCover T κ κ q :=
  cofinalAt_of_coding (fun S => familyGuest C S hκ hm h₂) (readHostTypes C)
    (fun S H h => guest_sub_hostTypes C S hκ hm h₂ H h) q h

#print axioms catalog_lower
end Catalogues
end
end IU.Root.BlockIncidence.WholeStar
