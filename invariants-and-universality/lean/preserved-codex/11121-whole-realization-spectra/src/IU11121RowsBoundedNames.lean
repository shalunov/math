import IU11121RowsThirdModel
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C Z₀ E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} (P : Presentation O)

theorem name_slice (Z₀ a : V.obj) (hT : V.Product Z₀ P.carrier T) :
    ∃ n, V.mem n (V.power T) ∧ ∀ (G : Set V.obj) (g : Generic O G) z,
      g.mem z (g.name n) ↔ g.mem z (g.name a) ∧ ∃ u, V.mem u Z₀ ∧ g.name u = z := by
  obtain ⟨n,hn⟩ := V.cut T (push P.edges (V.env a))
    (fun e => ∃ u p, e 0 = V.ordered u p ∧ Belongs V (e 1) p u (e 2)) (by
      apply D.some
      apply D.some
      exact (D.orderedEq V 2 1 0).both (dBelongs V 3 0 1 4))
  refine ⟨n,(V.laws.power_spec _ _).mpr (fun _ m => ((hn _).mp m).1),?_⟩
  have test (u p : V.obj) (hp : O.valid p) : V.atPair n u p ↔ V.mem u Z₀ ∧ InName O p u a := by
    have eq : Belongs V P.edges p u a ↔ InName O p u a :=
      interpret_iff P (.mem 0 1) (push u (V.env a)) hp
    constructor
    · intro m
      obtain ⟨c,v,q,e,h⟩ := (hn _).mp m
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      exact ⟨((product_entry hT u p).mp c).1,eq.mp h⟩
    · rintro ⟨hu,h⟩
      exact (hn _).mpr ⟨(product_entry hT _ _).mpr ⟨hu,(P.valid _).mpr hp⟩,u,p,rfl,eq.mpr h⟩
  intro G g z
  rw [g.members z n]
  constructor
  · rintro ⟨u,p,hp,m,rfl⟩
    obtain ⟨hu,h⟩ := (test u p (g.valid p hp)).mp m
    exact ⟨show Member O G u a from ⟨p,hp,h⟩,u,hu,rfl⟩
  · rintro ⟨m,u,hu,rfl⟩
    obtain ⟨p,hp,h⟩ := show Member O G u a from m
    exact ⟨u,p,hp,(test u p (g.valid _ hp)).mpr ⟨hu,h⟩,rfl⟩

include P in
theorem stage_name_bound (A : V.obj) :
    ∃ B, ∀ a, ∃ n, V.mem n B ∧ ∀ (G : Set V.obj) (g : Generic O G),
      g.mem (g.name a) (g.name A) → g.name n = g.name a := by
  obtain ⟨Z₀,t,hD⟩ := ground_transitive_cover V A
  obtain ⟨T,hT⟩ := V.cartesian Z₀ P.carrier
  refine ⟨V.power T,fun a => ?_⟩
  obtain ⟨n,hn,eq⟩ := name_slice P Z₀ a hT
  refine ⟨n,hn,fun G g m => extensional P g _ _ fun z => (eq G g z).trans ?_⟩
  refine and_iff_left_of_imp fun mz => ?_
  obtain ⟨u,p,hp,hu,e⟩ := (g.members _ A).mp m
  rw [← e] at mz
  obtain ⟨v,q,hq,hv,ev⟩ := (g.members _ u).mp mz
  have mu := trans_child (R := O) t hD (p := p) ⟨p,self (g.valid _ hp),hu⟩
  exact ⟨v,trans_child (R := O) t mu (p := q) ⟨q,self (g.valid _ hq),hv⟩,ev⟩

end
end IU11121.Spectra.FreshRows
