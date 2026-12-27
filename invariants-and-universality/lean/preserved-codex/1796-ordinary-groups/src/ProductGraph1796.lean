import GroupValues1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

def inverseName (D : WTests.{u}) : W.{u} :=
  .sup D.carrier.idx (fun i => pair (D.carrier.item i) (D.inv (D.carrier.item i)))
    D.carrier.weight

structure Names (M : Hull.{u}) (D : WTests.{u}) : Prop where
  packaged : Own M (pack D)
  product : Own M (multGraph D)
  inverse : Own M (inverseName D)
  family : Own M D.U
  split : ∀ i j : D.carrier.idx, Has M (i,j) ↔ Has M i ∧ Has M j

theorem names : ∀ᶠ M in club, ∀ D : WTests.{u}, Own M D → Names M D := by
  apply IU1794.Extension.diagonal
  intro D
  filter_upwards [own (pack D),own (multGraph D),own (inverseName D),own D.U,
    product_slots D.carrier.idx D.carrier.idx] with M p q r s t
  exact ⟨p,q,r,s,t⟩

variable (l : Linked H m)
include l

theorem packed (d : Local M D) (n : Names M D) (ac : Access G Label.{u}) :
    (read H (pack D)).Equiv (pairSet (car H D) (pairSet (read H D.unit)
      (pairSet (read H (multGraph D)) (read H (graph D.U))))) := by
  have p := m.laws.pairs
  have g := (ac.code _ n.family).1
  have z := p _ n.product _ g
  exact (l.toChart.pair d.car (p _ d.one _ z)).trans (pairSet_congr (.refl _)
    ((l.toChart.pair d.one z).trans (pairSet_congr (.refl _) (l.toChart.pair n.product g))))

theorem prod_at (n : Names M D) (x y : Points G d) :
    pairSet (pairSet (pt H x) (pt H y)) (pt H (x*y)) ∈ read H (multGraph D) := by
  have p := m.laws.pairs _ x.owned _ y.owned
  apply (PSet.Mem.congr_left ((l.toChart.pair p (x*y).owned).trans
    (pairSet_congr (l.toChart.pair x.owned y.owned) (.refl _)))).mp
  apply (member l (m.laws.pairs _ p _ (x*y).owned) n.product).mpr
  rw [In,Groups.graph_mem]
  exact G.meet (G.meet x.full y.full) (Points.mul x y)

theorem prod_edges (d : Local M D) (n : Names M D) :
    Edges (read H (multGraph D)) (both (fun x : Points G d => pt H x) (fun y : Points G d => pt H y))
      (fun i => pt H (i.1 * i.2)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨⟨i,j⟩,hij,u,t⟩ := (eval_mem _ _ _ _).mp hz
    obtain ⟨hi,hj⟩ := (n.split i j).mp hij
    have h₁ := l.cl.item _ d.car _ hi
    have h₂ := l.cl.item _ d.car _ hj
    have w : G.holds (D.carrier.weight i ⊓ D.carrier.weight j) := (l.proj _).mpr u
    let x := Points.make d _ h₁ (G.mono (entry_mem _ i) (G.inf.mp w).1)
    let y := Points.make d _ h₂ (G.mono (entry_mem _ j) (G.inf.mp w).2)
    have ex : Same G x.raw (D.carrier.item i) := Points.raw_make _ _ _ _
    have ey : Same G y.raw (D.carrier.item j) := Points.raw_make _ _ _ _
    have p := m.laws.pairs _ h₁ _ h₂
    have h₃ := d.mul _ h₁ _ h₂
    refine ⟨(x,y),t.trans ((l.toChart.pair p h₃).trans (pairSet_congr ?_ ?_))⟩
    · exact (l.toChart.pair h₁ h₂).trans (pairSet_congr
        ((equal l x.owned h₁).mpr ex).symm ((equal l y.owned h₂).mpr ey).symm)
    · exact ((equal l (x*y).owned h₃).mpr (Points.mul_congr ex ey)).symm
  · rintro ⟨⟨x,y⟩,e⟩
    exact (PSet.Mem.congr_left e).mpr (prod_at l n x y)

end IU1796.OrdinaryGroups
