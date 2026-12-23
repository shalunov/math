module
public import MarkedBodyCodeExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
open OpenMenu MenuNormalization MenuTheorem
noncomputable section
variable {D L : Type u} {θ : Cardinal.{u}}

theorem diagram_card_le (hθ : ℵ₀ ≤ θ) (hD : Cardinal.mk D ≤ θ) (hL : Cardinal.mk L ≤ θ) :
    Cardinal.mk (Diagram D L) ≤ 2 ^ θ := by
  let f (A : Diagram D L) : Set D × Set D × Set (D × D × D) × Set (D × L) × D :=
    ⟨A.points,A.tags,A.edge,A.mark,A.center⟩
  have hf : Function.Injective f := by
    rintro ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩ he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ : a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' :=
      ⟨congrArg Prod.fst he,congrArg (fun p => p.2.1) he,congrArg (fun p => p.2.2.1) he,
        congrArg (fun p => p.2.2.2.1) he,congrArg (fun p => p.2.2.2.2) he⟩
    rfl
  have hI : ℵ₀ ≤ (2 : Cardinal.{u}) ^ θ := hθ.trans (Cardinal.cantor θ).le
  have hD₂ : Cardinal.mk (D × D) ≤ θ := by
    simp only [Cardinal.mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' hD hD).trans_eq (Cardinal.mul_eq_self hθ)
  have hD₃ : Cardinal.mk (D × D × D) ≤ θ := by
    rw [Cardinal.mk_prod]
    simpa only [Cardinal.lift_id] using (mul_le_mul' hD hD₂).trans_eq (Cardinal.mul_eq_self hθ)
  have hDL : Cardinal.mk (D × L) ≤ θ := by
    simp only [Cardinal.mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' hD hL).trans_eq (Cardinal.mul_eq_self hθ)
  have hP {X : Type u} (hX : Cardinal.mk X ≤ θ) : Cardinal.mk (Set X) ≤ 2 ^ θ := by
    rw [Cardinal.mk_set]
    exact Cardinal.power_le_power_left (by simp) hX
  have hM {X Y : Type u} (hX : Cardinal.mk X ≤ 2 ^ θ) (hY : Cardinal.mk Y ≤ 2 ^ θ) :
      Cardinal.mk (X × Y) ≤ 2 ^ θ := by
    simp only [Cardinal.mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' hX hY).trans_eq (Cardinal.mul_eq_self hI)
  exact (Cardinal.mk_le_of_injective hf).trans (hM (hP hD) (hM (hP hD) (hM (hP hD₃)
    (hM (hP hDL) (hD.trans (Cardinal.cantor θ).le)))))

variable {κ m b : Cardinal.{u}} {P : Palette.{u}}

abbrev SmallBodies (P : Palette.{u}) (κ m b θ : Cardinal.{u}) :=
  {A : Packet P κ m b // ∀ t, Cardinal.mk (A.sys.members t) ≤ θ}

def bodyNaming (hθ : ℵ₀ ≤ θ) (hb : b ≤ Order.succ θ) (A : SmallBodies P κ m b θ) :
    Naming A.val θ.ord.ToType :=
  ⟨Classical.choice ((Cardinal.le_def _ _).mp ((actual_carrier_le A.val hθ hb A.property).trans_eq
    (Cardinal.mk_ord_toType θ).symm)),
   Classical.choice ((Cardinal.le_def _ _).mp ((actual_tags_le A.val hθ hb A.property).trans_eq
    (Cardinal.mk_ord_toType θ).symm))⟩

theorem body_catalogue (hθ : ℵ₀ ≤ θ) (hB : ℵ₀ ≤ b) (hb : b ≤ Order.succ θ)
    (hCodes : Cardinal.mk (InfLevel κ) ≤ θ) :
    CofinalAt (fun (A B : SmallBodies P κ m b θ) => A.val ≤ B.val) (2 ^ θ) := by
  let F (A : SmallBodies P κ m b θ) := diagram (bodyNaming hθ hb A)
  let choose (d : Set.range F) : SmallBodies P κ m b θ := d.property.choose
  refine ⟨Set.range choose,Cardinal.mk_range_le.trans ((Cardinal.mk_subtype_le _).trans
    (diagram_card_le hθ (Cardinal.mk_ord_toType θ).le hCodes)),?_⟩
  intro A
  let d : Set.range F := ⟨F A,⟨A,rfl⟩⟩
  have he : F (choose d) = F A := d.property.choose_spec
  exact ⟨choose d,⟨d,rfl⟩,⟨equal_diagram_emb (bodyNaming hθ hb A)
    (bodyNaming hθ hb (choose d)) he.symm hB⟩⟩

#print axioms body_catalogue
end
end IU.Root.BlockIncidence.WholeStar.Body
