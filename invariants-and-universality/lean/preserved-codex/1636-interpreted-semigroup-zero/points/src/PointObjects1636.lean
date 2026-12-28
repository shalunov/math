import PointAddress1636

/-! Interpret a locally lawful multiplication by a set graph in the
quotient. Equality of named points is reflected, including in products. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632 IU1645
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {p : A} {M : Hosts.Semi A}

def pointSet (M : Hosts.Semi A) : Name A :=
  .sup (Hosts.Point A) addr M.carrier

theorem has_point (l : M.Laws p) (h : U.holds p) (x : Hosts.Point A) :
    pt U x ∈ obj U (pointSet M) ↔ U.holds (M.carrier x) := by
  change U.holds (⨆ y, M.carrier y ⊓ beq (addr x) (addr y)) ↔ _
  simp only [addr_eq]
  constructor
  · intro he
    refine U.up ?_ (U.meet h he)
    rw [inf_iSup_eq]
    exact iSup_le fun y => l.ext _ inf_le_left y x
      (inf_le_right.trans inf_le_left) (Hosts.rev (inf_le_right.trans inf_le_right))
  · exact U.up (le_iSup_of_le x (le_inf le_rfl (Hosts.refl ..)))

theorem point_sub (U : Ultra A) (M : Hosts.Semi A) :
    Sub (obj U (pointSet M)) (card U lam) := by
  rw [card,ordinal,sub_obj]
  exact U.up (le_iInf fun i => le_himp_iff.mpr (addr_total (show Hosts.Point A from i))) U.top

theorem point_rep (l : M.Laws p) (h : U.holds p) {a : Obj U}
    (ha : a ∈ obj U (pointSet M)) : ∃ x, pt U x = a ∧ U.holds (M.carrier x) := by
  obtain ⟨x,rfl⟩ := points U a (point_sub U M _ ha)
  exact ⟨x,rfl,(has_point l h x).mp ha⟩

theorem has_mul (l : M.Laws p) (h : U.holds p)
    {x y : Hosts.Point A} (hx : U.holds (M.carrier x)) (hy : U.holds (M.carrier y)) :
    U.holds (M.carrier (M.mul x y)) :=
  U.up (l.mul_mem _ inf_le_left x y (inf_le_right.trans inf_le_left)
    (inf_le_right.trans inf_le_right)) (U.meet h (U.meet hx hy))

def pairValue (M : Hosts.Semi A) (j : Hosts.Point A × Hosts.Point A) :=
  pair (pair (addr j.1) (addr j.2)) (addr (M.mul j.1 j.2))

theorem point_link (l : M.Laws p) (h : U.holds p)
    {x y : Hosts.Point A} (hx : U.holds (M.carrier x)) (hy : U.holds (M.carrier y))
    (z : Hosts.Point A) :
    App (obj U (listName (pairValue M))) (pt U x) (pt U y) (pt U z) ↔ pt U z = pt U (M.mul x y) := by
  rw [App,Edge,pt,pt,pt,opair_at,opair_at,mem_obj,list_mem]
  simp only [pairValue,canonicalPair_beq_eq,addr_eq]
  rw [show obj U (addr z) = pt U z from rfl,pt_eq]
  constructor
  · intro e
    refine U.up ?_ (U.meet (U.meet h (U.meet hx hy)) e)
    rw [inf_iSup_eq]
    refine iSup_le fun j => Test.trans (inf_le_right.trans inf_le_right) (Hosts.rev ?_)
    exact l.mul_congr _ (inf_le_left.trans inf_le_left) _ _ _ _
      (inf_le_left.trans (inf_le_right.trans inf_le_left))
      (inf_le_left.trans (inf_le_right.trans inf_le_right))
      (inf_le_right.trans (inf_le_left.trans inf_le_left))
      (inf_le_right.trans (inf_le_left.trans inf_le_right))
  · exact U.up (le_iSup_of_le (x,y) (le_inf (le_inf (Hosts.refl ..) (Hosts.refl ..)) le_rfl))

structure PointModel (M : Hosts.Semi A) (U : Ultra A) (X G : Obj U) : Prop where
  shape : X = obj U (pointSet M)
  law : Binary X G
  at_point : ∀ x y, U.holds (M.carrier x) → U.holds (M.carrier y) →
    App G (pt U x) (pt U y) (pt U (M.mul x y))

theorem point_graph (M : Hosts.Semi A) :
    ∃ G : Name A, ∀ p, M.Laws p → ∀ U : Ultra A, U.holds p →
      PointModel M U (obj U (pointSet M)) (obj U G) := by
  let X := pointSet M
  let raw := listName (pairValue M)
  obtain ⟨G,g⟩ := Local.cut (S := fun V z => z ∈ obj V raw)
    (fun z => (SectionName.raw z).belongs (.raw raw)) (prodName (prodName X X) X)
  refine ⟨G,fun p l U h => ?_⟩
  have sub : Sub (obj U G) (product (product (obj U X) (obj U X)) (obj U X)) := by
    rw [prod_obj,prod_obj];exact fun z hz => ((g U z).mp hz).1
  have app (x y) (hx : U.holds (M.carrier x)) (hy : U.holds (M.carrier y)) :
      App (obj U G) (pt U x) (pt U y) (pt U (M.mul x y)) := by
    rw [App,Edge,g,← prod_obj,← prod_obj,pair_iff,pair_iff]
    exact ⟨⟨⟨(has_point l h _).mpr hx,(has_point l h _).mpr hy⟩,
      (has_point l h _).mpr (has_mul l h hx hy)⟩,(point_link l h hx hy _).mpr rfl⟩
  refine ⟨rfl,⟨sub,?_⟩,app⟩
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := (prod_iff U ..).mp hd
  obtain ⟨x,rfl,hx⟩ := point_rep l h ha
  obtain ⟨y,rfl,hy⟩ := point_rep l h hb
  refine ⟨_,⟨(has_point l h _).mpr (has_mul l h hx hy),app x y hx hy⟩,fun z hz => ?_⟩
  obtain ⟨v,rfl,_⟩ := point_rep l h hz.1
  exact (point_link l h hx hy v).mp ((g U _).mp hz.2).2
end IU.Model1636.Extension
