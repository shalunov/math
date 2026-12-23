module
public import OrdinalFanShapeExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.OrdinalFans
noncomputable section
variable {μ : Cardinal.{u}} {S T : Set (Pos μ)}
open Ordinal

def height (x : V S) : Ordinal.{u} :=
  match x.val with
  | .inr a :: _ => code a
  | _ => 0

theorem height_lt {x y : V S} (hx : x ≠ root S) (h : child S x y) :
    height y < height x := by
  obtain ⟨a,ha⟩ := h
  rcases x with ⟨l,hl⟩
  cases l with
  | nil => exact (hx (Subtype.ext rfl)).elim
  | cons b l =>
    obtain ⟨ys,hys⟩ := y
    change ys = a :: b :: l at ha
    subst ys
    cases a with
    | inl a => exact (List.cons_ne_nil _ _ hys).elim
    | inr a =>
      cases b with
      | inl b => exact hys.elim
      | inr b => exact hys.1

theorem height_has_child {x : V S} {c : Ordinal.{u}} (h : c < height x) :
    ∃ y : V S, child S x y ∧ height y = c := by
  rcases x with ⟨l,hl⟩
  cases l with
  | nil => exact (not_lt_zero h).elim
  | cons a l =>
    cases a with
    | inl a => exact (not_lt_zero h).elim
    | inr a =>
      change c < code a at h
      let d := below c (h.trans (code_lt a))
      let y : V S := ⟨.inr d :: .inr a :: l,⟨(code_below _ _).trans_lt h,hl⟩⟩
      exact ⟨y,⟨.inr d,rfl⟩,code_below _ _⟩

def Leaf {X : Type u} (G : SimpleGraph X) (x : X) : Prop :=
  ∀ y z, G.Adj x y → G.Adj x z → y = z

theorem intermediate_not_leaf {x y z : V S} (h : child S x y) (k : child S y z) :
    ¬ Leaf (graph S) y := by
  intro hf
  have q := hf x z (Or.inr h) (Or.inl k)
  have q₁ := child_rank S h
  have q₂ := child_rank S k
  rw [q] at q₁
  omega

theorem leaf_child_unique {x y z : V S} (hx : x ≠ root S)
    (hy : child S x y) (hz : child S x z) (hyL : Leaf (graph S) y) (hzL : Leaf (graph S) z) :
    y = z := by
  have hZero {w : V S} (h : child S x w) (hL : Leaf (graph S) w) : height w = 0 := by
    by_contra hn
    obtain ⟨v,hv,_⟩ := height_has_child (pos_iff_ne_zero.mpr hn)
    exact intermediate_not_leaf h hv hL
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hz
  rcases y with ⟨l,hl⟩
  rcases z with ⟨j,hj⟩
  change l = _ at ha
  change j = _ at hb
  subst l
  subst j
  cases a with
  | inl a => exact (hx (Subtype.ext hl)).elim
  | inr a =>
    cases b with
    | inl b => exact (hx (Subtype.ext hj)).elim
    | inr b =>
      have he : code a = code b := (hZero ⟨_,rfl⟩ hyL).trans ((hZero ⟨_,rfl⟩ hzL).symm)
      exact Subtype.ext (congrArg (fun c => Sum.inr c :: x.val) (code_injective he))

def LeafTriple {X : Type u} (G : SimpleGraph X) (x : X) : Prop :=
  ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
    Leaf G a ∧ Leaf G b ∧ Leaf G c

def marker (S : Set (Pos μ)) (n : Fin 3) : V S := ⟨[.inl ⟨n⟩],rfl⟩

theorem marker_leaf (n : Fin 3) : Leaf (graph S) (marker S n) := by
  have hP (y : V S) (h : (graph S).Adj (marker S n) y) : y = root S := by
    rcases h with ⟨a,ha⟩|⟨a,ha⟩
    · have hy := y.property
      rw [ha] at hy
      cases a with
      | inl a => exact (List.cons_ne_nil _ _ hy).elim
      | inr a => exact hy.elim
    · exact Subtype.ext (List.cons.inj ha).2.symm
  exact fun y z hy hz => (hP y hy).trans (hP z hz).symm

theorem marker_inj : Function.Injective (marker S) := by
  intro a b h
  have h₀ := congrArg Subtype.val h
  exact ULift.up.inj (Sum.inl.inj (List.cons.inj h₀).1)

theorem root_character (x : V S) : LeafTriple (graph S) x ↔ x = root S := by
  constructor
  · rintro ⟨a,b,c,hab,hbc,hac,ha,hb,hc,hla,hlb,hlc⟩
    by_contra hn
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;>
      first
      | exact hab (leaf_child_unique hn ha hb hla hlb)
      | exact hbc (leaf_child_unique hn hb hc hlb hlc)
      | exact hac (leaf_child_unique hn ha hc hla hlc)
      | exact hab (child_unique_parent S ha hb)
      | exact hbc (child_unique_parent S hb hc)
      | exact hac (child_unique_parent S ha hc)
  · rintro rfl
    exact ⟨marker S 0,marker S 1,marker S 2,
      fun he => (by decide : (0 : Fin 3) ≠ 1) (marker_inj he),
      fun he => (by decide : (1 : Fin 3) ≠ 2) (marker_inj he),
      fun he => (by decide : (0 : Fin 3) ≠ 2) (marker_inj he),
      Or.inl ⟨_,rfl⟩,Or.inl ⟨_,rfl⟩,Or.inl ⟨_,rfl⟩,marker_leaf 0,marker_leaf 1,marker_leaf 2⟩

theorem leaf_image {X Y : Type u} {G : SimpleGraph X} {H : SimpleGraph Y}
    (e : G ≃g H) {x : X} (hx : Leaf G x) : Leaf H (e x) := by
  intro y z hy hz
  have hy' := e.symm.toHom.map_adj hy
  have hz' := e.symm.toHom.map_adj hz
  change G.Adj (e.symm (e x)) _ at hy' hz'
  rw [e.symm_apply_apply] at hy' hz'
  have hh := hx (e.symm y) (e.symm z) hy' hz'
  exact e.symm.injective hh

theorem iso_root (e : graph S ≃g graph T) : e (root S) = root T := by
  obtain ⟨a,b,c,hab,hbc,hac,ha,hb,hc,hla,hlb,hlc⟩ := (root_character (root S)).mpr rfl
  exact (root_character (e (root S))).mp ⟨e a,e b,e c,
    fun h => hab (e.injective h),fun h => hbc (e.injective h),fun h => hac (e.injective h),
    e.toHom.map_adj ha,e.toHom.map_adj hb,e.toHom.map_adj hc,leaf_image e hla,leaf_image e hlb,leaf_image e hlc⟩

#print axioms iso_root
end
end IU.Root.BlockIncidence.WholeStar.OrdinalFans
