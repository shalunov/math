import IU11122RecipeTailCeiling

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

/-- In a single membership model, measurable null enclosure for the signed
ray law implies arbitrarily cheap actual rational open length covers. -/
theorem null_hull_length (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (ma : V.mem a c) (zero : V.app η a = V.empty) (sub : V.sub Z a) :
    LebesgueLengthNull V Z := by
  have zs : V.sub Z S := fun y my => (V.laws.power_spec _ _).mp (rc.1.1 _ ma) _ (sub y my)
  obtain ⟨J,cat⟩ := open_catalog V
  obtain ⟨h,len⟩ := length_graph cat
  obtain ⟨R,sp⟩ := recipe_space V J
  obtain ⟨d,dy⟩ := make_dyadic V
  obtain ⟨W,π,sch⟩ := make_schedule V
  refine ⟨J,h,cat,len,?_⟩
  intro m mn pos
  let M : N V := ⟨m,mn⟩
  have hm : 0 < M := N.pos.mpr pos
  obtain ⟨f,mf,boxes⟩ := collect_clipped_open hs rc law ma zero sub dy hm
  obtain ⟨P,mP,rows⟩ := collect_clipped_recipes hs rc law zs dy hm cat len sch sp mf boxes
  have fam : BoxFamily V Z J R W π d M.val h P := ⟨cat,len,sch,sp,dy,mP,rows⟩
  obtain ⟨p,s,mp,tail,tot⟩ := fam.tail V.empty
  exact ⟨p,s,mp,fam.full_cover mp tail hs zs,(raw_length_totals len mp).mpr tot,
    fam.ceiling hm mp tail tot⟩

theorem signed_length_null_iff (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) (sub : V.sub Z S) :
    LebesgueLengthNull V Z ↔ ∃ a, V.mem a c ∧ V.app η a = V.empty ∧ V.sub Z a := by
  refine ⟨length_null_hull hs rc law sub,?_⟩
  rintro ⟨a,ma,zero,s⟩
  exact null_hull_length hs rc law ma zero s

theorem signed_length_positive_iff (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) (sub : V.sub Z S) :
    ¬ LebesgueLengthNull V Z ↔ NoNullHull V c η Z :=
  not_congr (signed_length_null_iff hs rc law sub)

/-- Agreement for every internal function on the entire signed line,
with positivity tested only by interval lengths. -/
def LengthAgreement (V : ZFCModel.{0}) (S : V.obj) :=
  ∀ f, V.Map f S S → ∃ g Z, LineContinuous V S g ∧ V.sub Z S ∧
    ¬ LebesgueLengthNull V Z ∧ ∀ x, V.mem x Z → V.app g x = V.app f x

theorem length_agreement_iff (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) :
    LengthAgreement V S ↔ AgreementFor V S c η := by
  constructor
  · intro h f mf
    obtain ⟨g,Z,cont,sub,pos,eq⟩ := h f mf
    exact ⟨g,Z,cont,sub,(signed_length_positive_iff hs rc law sub).mp pos,eq⟩
  intro h f mf
  obtain ⟨g,Z,cont,sub,pos,eq⟩ := h f mf
  exact ⟨g,Z,cont,sub,(signed_length_positive_iff hs rc law sub).mpr pos,eq⟩

end
end IU11122
