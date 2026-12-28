import IU11121RowsColumnNames
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

def CommonAt (d : MeasuredIteration V Z J) (F i : V.obj) {G : Set V.obj}
    (g : Generic (d.stages i).forcing G) (u : g.Domain) :=
  g.mem u (g.name (d.stages i).carrier) ∧
    ∀ p x, V.mem p F → V.atPair p i x →
      HasEdge g.mem (g.name (d.stages i).relation) u (g.name x)

theorem lower_row_spec [Countable V.obj] (d : MeasuredIteration V Z J)
    (code : PickFormula φ) (mi : V.mem i J)
    (row : LowerRow V φ (push d.history (V.env F)) i n) :
    V.mem n d.names ∧ (∀ j, V.mem j J → V.mem i j → ∀ H B c e a b,
      V.atPair d.history j (stageRecord V H B c e a b) → V.mem n B) ∧
    ∀ G (g : Generic (d.stages i).forcing G),
      (∃ u, CommonAt d F i g u) → CommonAt d F i g (g.name n) := by
  obtain ⟨H,S,c,e,a,b,U,X,rec',fc,prod,h⟩ := row
  obtain ⟨P,read⟩ := d.read i mi
  obtain ⟨rfl,rfl,rfl,rfl⟩ := read _ _ _ _ _ _ rec'
  obtain ⟨cmp,ev⟩ := (chosen_bound_iff P code).mp h
  refine ⟨cmp.fits d.room rec',fun _ mj ij _ _ _ _ _ _ r => cmp.later d.run rec' mj ij r,?_⟩
  rintro G g ⟨u,mu,ed⟩
  have val := ev G g (by
    refine ⟨u,mu,?_⟩
    intro y hy
    obtain ⟨p,x,mp,px,rfl⟩ := (family_name P g fc prod y).mp hy
    exact (edge_equiv (extension P g) _ _ _).mp (ed p x mp px))
  exact ⟨val.1,fun p x mp px => (edge_equiv (extension P g) _ _ _).mpr
    (val.2 _ ((family_name P g fc prod _).mpr ⟨p,x,mp,px,rfl⟩))⟩

theorem common_map [Countable V.obj] (d : MeasuredIteration V Z J)
    (sm : V.AtMost F V.omega) (good : ∀ p, V.mem p F → d.order.valid p) :
    ∃ s, Supported V J s ∧ NameBounds d s ∧
      (∀ i, Dom V.toSets s i ↔ ∃ p, V.mem p F ∧ Dom V.toSets p i) ∧
      ∀ i, Dom V.toSets s i → ∀ G (g : Generic (d.stages i).forcing G),
        (∃ u, CommonAt d F i g u) → CommonAt d F i g (g.name (V.app s i)) := by
  obtain ⟨S,sub,bnd,total⟩ := support_union (J:=J) sm (fun p m => (good _ m).1.1)
  obtain ⟨φ,code⟩ := lower_code
  obtain ⟨B,s,ms,ev⟩ := witness_function (A:=S) (lowerRowD V φ)
    (push d.history (V.env F)) (fun _ m => lower_row d code F (sub _ m))
  have named (i) (m : V.mem i S) := lower_row_spec d code (sub _ m) (ev _ m)
  have dom (i) : Dom V.toSets s i ↔ V.mem i S :=
    ⟨fun ⟨_,h⟩ => (pair_domain ms h).1,fun m => ⟨_,(ms.2 _ m).2⟩⟩
  refine ⟨s,⟨S,B,sub,bnd,ms⟩,⟨?_,?_⟩,fun i => (dom i).trans (total i),
    fun i m => (named _ ((dom _).mp m)).2.2⟩
  · intro i x h
    rw [← map_at ms h]
    exact (named _ (pair_domain ms h).1).1
  intro j mj H A c e a b rec' i x ij h
  rw [← map_at ms h]
  exact (named _ (pair_domain ms h).1).2.1 _ mj ij _ _ _ _ _ _ rec'

end
end IU11121.Spectra.FreshRows
