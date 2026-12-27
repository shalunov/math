import OrdinaryLists1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

open IU1796.WordHost

def tripleKey (i j k : ids M) :=
  GroupDiagram.address fixedK_uncountable.le (.inl (i.val,j.val,k.val))

def nearKey (i j : ids M) :=
  GroupDiagram.address fixedK_uncountable.le (.inr (i.val,j.val))

def BitNames (M : Hull.{u}) :=
  (∀ i j k : ids M, Own M (checked C (tripleKey i j k))) ∧
  ∀ i j : ids M, Own M (checked C (nearKey i j))

theorem bit_names : ∀ᶠ M in club, BitNames.{u} M := by
  let f := GroupDiagram.address fixedK_uncountable.{u}.le
  filter_upwards [diagonalS fun i => diagonalS fun j => diagonalS fun k =>
    own (checked C (f (.inl (i,j,k)))),diagonalS fun i => diagonalS fun j =>
      own (checked C (f (.inr (i,j))))] with M p q
  exact ⟨fun i j k => p _ i.property _ j.property _ k.property,
    fun i j => q _ i.property _ j.property⟩

def TestsAgree (H : FilterOn M Cube.Condition.{u}) (D : WTests.{u}) (X : SetObj.{u})
    (f : ids M → SetObj.{u}) :=
  (∀ i j k : ids M, idx M (tripleKey i j k) ∈ X ↔
    MulAt (read H (multGraph D)) (f i) (f j) (f k)) ∧
  ∀ i j : ids M, idx M (nearKey i j) ∈ X ↔ f j ∈ nb H D i

theorem tests_agree (l : Linked H m) (n : Names M D) (b : BitNames M)
    {x : W.{u}} (hx : Own M x) (s : Base G d) :
    letI := s.basis.topology
    ∀ P : GroupDiagram.Data G K (Points G d), P.U = Points.U G d →
      GroupDiagram.Describes fixedK_uncountable.le x P →
      TestsAgree H D (read H x) (fun i => pt H (P.d i)) := by
  let _ := s.basis.topology
  intro P e t
  have oldKey (i : Label.{u}) (h : Own M (checked C i)) :
      idx M i ∈ read H x ↔ In G (checked C i) x := by
    simpa only [idx,checked,read,eval_check] using member l h hx
  constructor
  · intro i j k
    rw [oldKey _ (b.1 i j k),mul_at l n (.refl (pt H (P.d i))) (.refl (pt H (P.d j)))]
    exact (t.1 i j k).trans ⟨fun h => h ▸ PSet.Equiv.refl _,fun h => (unique l d h).symm⟩
  · intro i j
    rw [oldKey _ (b.2 i j),read_nb l,← e]
    exact t.2 i j

/-- One original diagram index, with literal bit and graph semantics. -/
def DiagramValues (H : FilterOn M Cube.Condition.{u}) (G : Generic M C.{u}) :=
  ∃ L : W.{u}, Own M L ∧ read H L ∈ extension H ∧ ∀ D, Own M D → Based D →
    ∃ (d : Local M D) (s : Base G d), Corresponds H s ∧
      letI := s.basis.topology
      ∃ P : GroupDiagram.Data G K (Points G d), P.U = Points.U G d ∧
        ∃ i : Places.{u}, Has M i ∧ ∃ x, IU1794.Extension.Link G (IU1794.Power.name C K) L i x ∧
          GroupDiagram.Describes fixedK_uncountable.le x P ∧
          pairSet (idx M i) (read H x) ∈ read H L ∧ read H x ∈ extension H ∧
          Spans (car H D) (fun j => pt H (P.d j)) ∧
          TestsAgree H D (read H x) (fun j => pt H (P.d j))

theorem diagram_values (l : Linked H m) (k : Ready G) (ax : Axis M powerIndex)
    (q : BitNames M) (r : RealizesAll H G) (v : DenseDiagrams G) : DiagramValues H G := by
  obtain ⟨L,hL,_,index,_⟩ := v.1
  refine ⟨L,hL,inside l hL,fun D hD b => ?_⟩
  obtain ⟨d,s,c⟩ := (r.1 D hD b).2
  let _ := s.basis.topology
  let _ := s.basis.isTopologicalGroup
  let _ := s.separated
  obtain ⟨_,_,⟨f,hf,Q,hQ,_,t⟩,_⟩ := k.interp D hD b
  let g := MonoidHom.id (Points G d)
  have w : GroupDiagram.ReadsDense G K Points.raw g f Q :=
    ⟨IsEmbedding.id,denseRange_id,hf,hQ,t⟩
  obtain ⟨P,_,e⟩ := (v.2.2 _ _ _ _ _ _ g f Q (v.2.1 D hD d s) w).1
  have eq : P.U = Points.U G d := funext e
  obtain ⟨i,hi,x,hx,z⟩ := index _ P
  refine ⟨d,s,c,P,eq,i,hi,x,hx,z,(ordinal_at l ax hi hL hx.1).mpr hx.2.2,
    inside l hx.1,fun y => ?_,tests_agree l (k.code D hD) q hx.1 s P eq z⟩
  constructor
  · intro hy
    obtain ⟨a,h⟩ := (c.range y).mp hy
    obtain ⟨j,rfl⟩ := P.onto a
    exact ⟨j,h⟩
  exact fun ⟨j,h⟩ => (c.range y).mpr ⟨P.d j,h⟩

end IU1796.OrdinaryGroups
