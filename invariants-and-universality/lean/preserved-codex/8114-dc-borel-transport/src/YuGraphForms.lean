import YuWordPermutation

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

variable {R : Real M → Real M → Prop}

/-- A partial, single-valued coded graph extends to a total coded map
with default all zeros. No choice of a representative of a class. -/
theorem extend_graph (dc : DC M) (b : Coded (sq M) (fun p => R p.1 p.2))
    (single : ∀ x y z, R x y → R x z → y = z) :
    ∃ f, RealMap f ∧ ∀ x y, R x y → f x = y := by
  let p := fun x i => ∃ y, R x y ∧ bit y i = 1
  have d : RuleIn p := by
    intro Γ A r i u n
    apply D.exR
    let y := RV.view (V.last A)
    exact (joint_code b (Num.const 0) u.up y).and ((bitD y n.up).eq (Num.const _))
  have h (i) : Coded (cant M) (fun x => p x i) := by
    apply project dc (R:=fun x y => R x y ∧ bit y i = 1)
    · exact coded_and _ b (on_square (R:=fun _ y => bit y i = 1) ((right dc).coord i))
    exact fun x => ⟨M.empty,fun y z l k _ => single _ _ _ l.1 k.1⟩
  refine ⟨_,form_map d h,fun x y m => Real.by_bit fun i => ?_⟩
  rw [bit_eq,form_bit d]
  exact ⟨fun ⟨z,q,r⟩ => (single _ _ _ q m) ▸ r,fun r => ⟨_,m,r⟩⟩

theorem realMap_iff_graph (dc : DC M) (f : Real M → Real M) :
    RealMap f ↔ HasEvaluation (sq M) (fun p => f p.1 = p.2) := by
  refine ⟨fun h => h.graph dc,fun t => ?_⟩
  obtain ⟨g,m,w⟩ := extend_graph dc (R:=fun x y => f x = y)
    ((coded_iff_evaluation _ _).mpr t) (fun _ _ _ a b => a.symm.trans b)
  rwa [show g = f from funext (fun x => w x _ rfl)] at m

namespace Presentation
variable {L : Presentation M} {E P₀ G : M.obj}

/-- Direct graph formulation on X with no ambient extension. -/
structure GraphSelector (L : Presentation M) (E P₀ G : M.obj) : Prop where
  supported : ∀ z, M.mem z G → ∃ a, M.mem a L.X ∧ ∃ y : Real M, z = M.ordered a y.v
  graph : Coded (sq M) (fun p => L.Section G p.1 p.2)
  total : ∀ a, M.mem a L.X → ∃ y : Real M, M.mem (M.ordered a y.v) G
  single : ∀ a, M.mem a L.X → ∀ y z : Real M, M.mem (M.ordered a y.v) G →
    M.mem (M.ordered a z.v) G → y = z
  contained : M.sub G P₀
  invariant : ∀ a b, M.mem a L.X → M.mem b L.X → M.mem (M.ordered a b) E →
    ∀ y z : Real M, M.mem (M.ordered a y.v) G → M.mem (M.ordered b z.v) G → degree y = degree z

theorem graph_from_selector (dc : DC M) {v : Real M → Real M} (h : L.Selects E P₀ v) :
    ∃ G, L.GraphSelector E P₀ G := by
  obtain ⟨m,⟨G,g⟩,p,e⟩ := h
  have u (a) (y : Real M) : M.mem (M.ordered a y.v) G ↔ M.mem a L.X ∧ v (L.name a) = y := by
    rw [g]
    constructor
    · rintro ⟨b,l,t⟩
      obtain ⟨rfl,s⟩ := op_inj (M:=M) t
      exact ⟨l,Real.ext s.symm⟩
    rintro ⟨l,rfl⟩
    exact ⟨_,l,rfl⟩
  refine ⟨G,?_,?_,fun a l => ⟨_,(u a _).mpr ⟨l,rfl⟩⟩,?_,?_,?_⟩
  · intro z l
    obtain ⟨a,k,t⟩ := (g z).mp l
    exact ⟨a,k,_,t⟩
  · let S := fun x => ∃ a, M.mem a L.X ∧ L.name a = x
    have b : Coded (sq M) (fun p => S p.1) :=
      on_square (R:=fun x _ => S x) (((left dc).asChart dc).pull dc (to_borel _ L.image))
    apply coded_congr _ (coded_and _ b ((coded_iff_evaluation _ _).mpr (m.graph dc)))
    rintro ⟨x,y⟩
    change (∃ a, M.mem a L.X ∧ L.name a = x ∧ M.mem (M.ordered a y.v) G) ↔ S x ∧ v x = y
    constructor
    · rintro ⟨a,l,rfl,t⟩
      exact ⟨⟨_,l,rfl⟩,((u _ _).mp t).2⟩
    rintro ⟨⟨a,l,rfl⟩,rfl⟩
    exact ⟨a,l,rfl,(u _ _).mpr ⟨l,rfl⟩⟩
  · exact fun _ _ _ _ a b => ((u _ _).mp a).2.symm.trans ((u _ _).mp b).2
  · intro z l
    obtain ⟨a,k,rfl⟩ := (g _).mp l
    exact p a k
  intro a b i j t y z r s
  rw [← ((u _ _).mp r).2,← ((u _ _).mp s).2]
  exact e a b i j t

theorem selector_from_graph (dc : DC M) (h : L.GraphSelector E P₀ G) :
    ∃ v, L.Selects E P₀ v := by
  have one (x y z) (s : L.Section G x y) (t : L.Section G x z) : y = z := by
    obtain ⟨a,l,p,w⟩ := s
    obtain ⟨b,k,q,u⟩ := t
    obtain rfl := L.injective _ _ l k (p.trans q.symm)
    exact h.single _ l _ _ w u
  obtain ⟨v,m,r⟩ := extend_graph dc h.graph one
  have g (a) (i : M.mem a L.X) : M.mem (M.ordered a (v (L.name a)).v) G := by
    obtain ⟨y,s⟩ := h.total a i
    rwa [r _ _ ⟨a,i,rfl,s⟩]
  exact ⟨v,m,L.graph_of_map m,fun a i => h.contained _ (g a i),
    fun a b i j l => h.invariant _ _ i j l _ _ (g a i) (g b j)⟩
end Presentation

def GraphUniform (M : Model.{u}) :=
  ∀ (L : Presentation M) (E P : M.obj), L.CBER E → L.PositiveField P →
    ∃ G, L.GraphSelector E P G

theorem uniform_iff_graph (dc : DC M) : Uniform M ↔ GraphUniform M := by
  constructor
  · intro h L E P e b
    obtain ⟨v,z⟩ := h L E P e b
    exact Presentation.graph_from_selector dc z
  intro h L E P e b
  obtain ⟨G,z⟩ := h L E P e b
  exact Presentation.selector_from_graph dc z

end IU8114.Transport
