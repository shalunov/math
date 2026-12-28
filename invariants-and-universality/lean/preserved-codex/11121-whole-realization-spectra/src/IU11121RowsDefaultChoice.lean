import IU11121RowsConditionalNames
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

variable {R : V.obj} {st : Forcing.Stage V.toSets}

theorem edge_subset_name [Countable V.obj] (P : Presentation O) (u A E a : V.obj) :
    ∃ b, ∀ G (g : Generic O G), u ∈ G → ∀ x,
      g.mem x (g.name b) ↔ g.mem x (g.name A) ∧ HasEdge g.mem (g.name E) x (g.name a) := by
  have code : UniversalCode (fun M s => ∀ x, M.mem x (s 0) ↔
      M.mem x (s 1) ∧ M.atPair (s 2) x (s 3)) := by
    repeat' first | apply UniversalCode.every | apply UniversalCode.iff | apply UniversalCode.both |
      apply UniversalCode.atom | apply UniversalCode.entry
  obtain ⟨b,ev⟩ := supply_name P u code (push A (push E (V.env a))) (by
    intro G g _
    let W := extension P g
    exact W.cut (g.name A) (push (g.name E) (W.env (g.name a)))
      (fun z => W.atPair (z 1) (z 0) (z 2)) (by sets16410))
  refine ⟨b,?_⟩
  intro G g ug x
  exact (ev G g ug x).trans (and_congr_right fun _ => (edge_equiv (extension P g) _ _ _).symm)

def AllowedAt (st : Forcing.Stage V.toSets) (p k : V.obj) {G : Set V.obj}
    (g : Generic st.forcing G) (x : g.Domain) :=
  g.mem x (g.name st.carrier) ∧ (Dom V.toSets p k →
    HasEdge g.mem (g.name st.relation) x (g.name (V.app p k)))

theorem choose_default [Countable V.obj] (P : Presentation st.forcing)
    (total : ∀ G (g : Generic st.forcing G), u ∈ G → ∃ y, AllowedAt st p k g y)
    (ok : ∀ v x, V.atPair R v x → Forcing.Refines st.forcing v u ∧
      ∀ G (g : Generic st.forcing G), v ∈ G → AllowedAt st p k g (g.name x))
    (unique : ∀ v x w y z, V.atPair R v x → V.atPair R w y →
      Forcing.Refines st.forcing z v → Forcing.Refines st.forcing z w → x = y) :
    ∃ n, CompactName V P.carrier st.carrier n ∧
      (∀ G (g : Generic st.forcing G), u ∈ G → AllowedAt st p k g (g.name n)) ∧
      ∀ v y, V.atPair R v y → ∀ G (g : Generic st.forcing G), v ∈ G → g.name n = g.name y := by
  have ex : ∃ b, ∀ G (g : Generic st.forcing G), u ∈ G → ∀ x,
      g.mem x (g.name b) ↔ AllowedAt st p k g x := by
    by_cases m : Dom V.toSets p k
    · obtain ⟨b,h⟩ := edge_subset_name P u st.carrier st.relation (V.app p k)
      exact ⟨b,fun G g ug x => (h G g ug x).trans
        (and_congr_right fun _ => ⟨fun e _ => e, fun e => e m⟩)⟩
    exact ⟨st.carrier,fun _ _ _ _ => ⟨fun h => ⟨h,fun d => (m d).elim⟩,And.left⟩⟩
  obtain ⟨b,h⟩ := ex
  obtain ⟨a,_,val,force⟩ := conditional_name P u (R:=R) (A:=b) (by
    intro G g ug
    obtain ⟨y,hy⟩ := total G g ug
    exact ⟨y,(h G g ug y).mpr hy⟩) (by
      intro v x m
      obtain ⟨vu,ev⟩ := ok v x m
      exact ⟨vu,fun G g vg => (h G g (g.weaker _ vg _ vu) _).mpr (ev G g vg)⟩) unique
  obtain ⟨n,cmp,eq⟩ := compact_name P st.carrier a
  have allow (G) (g : Generic st.forcing G) (ug : u ∈ G) := (h G g ug _).mp (val G g ug)
  refine ⟨n,cmp,?_,?_⟩
  · intro G g ug
    rw [eq G g (allow G g ug).1]
    exact allow G g ug
  intro v y m G g vg
  exact (eq G g (allow G g (g.weaker _ vg _ (ok _ _ m).1)).1).trans (force v y m G g vg)

end
end IU11121.Spectra.FreshRows
