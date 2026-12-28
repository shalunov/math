import IU11121RowsShadowPiece
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem charge_on (al : FieldE V i b) (sd : FieldE V i d) (sub : V.sub b d)
    (pr : ChargeE V d μ) (ma : V.mem a d) :
    ∃ f, ChargeE V b f ∧ ∀ u, V.mem u b → qty V f u = qty V μ (meetE V u a) := by
  obtain ⟨r,hr⟩ := V.relate b (money V) (push a (V.env μ))
    (fun s => ∃ y, Intersection V.toSets (s 0) (s 2) y ∧ V.atPair (s 3) y (s 1))
    (by unfold Intersection;int16410)
  obtain ⟨f,mf,ev⟩ := select hr (by
    intro u mu
    have m := inM sd (sub _ mu) ma
    exact ⟨_,(pr.1.2 _ m).1,_,onM _ _ _,(pr.1.2 _ m).2⟩)
  have read (u) (mu : V.mem u b) : qty V f u = qty V μ (meetE V u a) := by
    obtain ⟨y,iy,p⟩ := ev u mu
    have e : y = meetE V u a := V.laws.ext _ _ fun z => (iy z).trans (onM _ _ _ _).symm
    subst y
    change V.atPair μ (meetE V u a) (V.app f u) at p
    apply amount_eq
    rw [qty_val mf mu,qty_val pr.1 (inM sd (sub _ mu) ma),map_at pr.1 p]
  refine ⟨_,⟨mf,?_⟩,read⟩
  intro u v t mu mv dis un
  rw [read _ mu,read _ mv,read _ (al.2.2.2 _ _ _ mu mv un)]
  apply pr.2 _ _ _ (inM sd (sub _ mu) ma) (inM sd (sub _ mv) ma)
  · exact fun z l r => dis z ((onM _ _ _ _).mp l).1 ((onM _ _ _ _).mp r).1
  intro z
  simp only [onM,un z]
  tauto

theorem restrict_parts (al : FieldE V i b) (sd : FieldE V i d) (sub : V.sub b d)
    (pr : ChargeE V d μ) (ma : V.mem a d) (hh : ChargeE V b h) (le : BelowE V b h μ) :
    ∃ f g, ChargeE V b f ∧ ChargeE V b g ∧ TotalE V b f g h ∧
      (∀ u, V.mem u b → qty V f u ≤ qty V μ (meetE V u a)) ∧
      (∀ u, V.mem u b → qty V g u ≤ qty V μ (meetE V u (omitE V i a))) := by
  obtain ⟨r,cr,er⟩ := charge_on al sd sub pr ma
  obtain ⟨s,cs,es⟩ := charge_on al sd sub pr (inO sd sd.2.1 ma)
  obtain ⟨f,g,cf,cg,tot,l,k⟩ := charge_decompose al hh cr cs (by
    intro u mu
    have e : meetE V u (omitE V i a) = omitE V u a := by
      apply V.laws.ext
      intro z
      rw [onM,onO,onO]
      exact and_congr_right fun p => and_iff_right (field_sub al mu z p)
    rw [er _ mu,es _ mu,e,charge_split sd pr (sub _ mu) ma]
    exact le u mu)
  exact ⟨_,_,cf,cg,tot,fun _ m => (l _ m).trans_eq (er _ m),fun _ m => (k _ m).trans_eq (es _ m)⟩

def TracesOn (V : ZFCModel.{0}) (a t u : V.obj) :=
  ∀ x, V.mem x a → (V.mem x t ↔ V.mem x u)

theorem restricted_descent (al : FieldE V i b) (sd : FieldE V i d)
    (se : FieldE V i e) (pr : ChargeE V d μ)
    (ch : ChargeE V b h) (le : ∀ u, V.mem u b → qty V h u ≤ qty V μ (meetE V u a))
    (tr : ∀ t, V.mem t e → ∃ u, V.mem u b ∧ TracesOn V a t u) :
    ∃ g, ChargeE V e g ∧
      (∀ t u, V.mem t e → V.mem u b → TracesOn V a t u → qty V g t = qty V h u) ∧
      ∀ t, V.mem t e → qty V g t ≤ qty V μ (meetE V t a) := by
  obtain ⟨L,hL⟩ := V.relate a a (V.env a) (fun s => s 0 = s 1) (by int16410)
  have toShadow (t u) (r : TracesOn V a t u) : Shadow V L t u := by
    intro x y p
    obtain ⟨v,w,mv,mw,e⟩ := hL.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    have eq : x = y := (hL.2 _ _ mv mw).mp p
    exact (r x mv).trans (by rw [eq])
  have vz : Vanishes V L b h := by
    intro u mu no
    have eq : meetE V u a = V.empty := by
      apply V.laws.ext
      intro x
      rw [onM]
      exact iff_of_false (fun p => no x x ((hL.2 _ _ p.2 p.2).mpr rfl) p.1) (V.laws.empty_spec _)
    have l := le u mu
    rw [eq,charge_zero sd pr] at l
    exact le_antisymm l (amount_nonneg _)
  obtain ⟨g,cg,ev⟩ := shadow_piece al se ch vz (fun t m =>
    (tr t m).imp fun _ h => ⟨h.1,toShadow _ _ h.2⟩)
  refine ⟨_,cg,fun _ _ mt mu h' => ev _ _ mt mu (toShadow _ _ h'),?_⟩
  intro t mt
  obtain ⟨u,mu,r⟩ := tr t mt
  have eq : meetE V t a = meetE V u a := by
    apply V.laws.ext
    intro x
    rw [onM,onM]
    exact and_congr_left (r x)
  rw [ev _ _ mt mu (toShadow _ _ r),eq]
  exact le u mu

end
end IU11121.Spectra.FreshRows
