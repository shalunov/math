import IU845ProductHull
import IU844Statement
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000

open FirstOrder FirstOrder.Language
def rename : IU844.L →ᴸ L where
  onFunction := fun _ f => Empty.elim f
  onRelation := fun _ h => h.down.symm ▸ (Sym.mem : Sym 2)

@[instance_reducible] def same : IU844.L.Structure M := rename.reduct M
attribute [local instance] same

theorem sameZF (Z : ZF M) : IU844.ZF M := by
  refine ⟨Z.ext,Z.empty,Z.pair,Z.union,Z.power,Z.infinity,Z.regular,?_,?_⟩
  · intro P hp a
    exact Z.sep a (fun x => x ∈ P) (Set.Definable.map_expansion hp rename)
  · intro R hr a
    exact Z.repl a (fun x y => (x,y) ∈ R) (Set.Definable.map_expansion hr rename)

theorem graph {P Q : M → Prop} (h : Graph f P Q) (eq : ∀ i, i ∈ₘ X ↔ P i) :
    IU844.Graph f X := by
  refine ⟨?_,fun i m => h.2 i ((eq i).mp m)⟩
  intro p pf
  obtain ⟨x,y,hx,_,e⟩ := h.1 p pf
  exact ⟨x,y,(eq x).mpr hx,e⟩

theorem maps : MapOn X Y f ↔ IU844.Maps f X Y := by
  constructor
  · intro hf
    exact ⟨graph hf (fun _ => Iff.rfl),fun _ _ _ e => (Graph.pair hf e).2⟩
  · intro hf
    refine ⟨?_,hf.1.2⟩
    intro p pf
    obtain ⟨x,y,hx,e⟩ := hf.1.1 p pf
    exact ⟨x,y,hx,hf.2 x y hx ⟨p,pf,e⟩,e⟩

theorem equip : Equinum X Y ↔ IU844.Equip X Y := by
  constructor
  · rintro ⟨f,hf,inj,onto⟩
    refine ⟨f,⟨maps.mp hf,?_⟩,inj⟩
    intro y hy
    obtain ⟨x,xy⟩ := onto y hy
    exact ⟨x,(Graph.pair hf xy).1,xy⟩
  · rintro ⟨f,⟨hf,onto⟩,inj⟩
    refine ⟨f,maps.mpr hf,inj,?_⟩
    intro y hy
    obtain ⟨x,_,xy⟩ := onto y hy
    exact ⟨x,xy⟩

theorem mul (Z : ZF M) (nw : n ∈ₘ w) :
    Mul w x y n ↔ IU844.NMul x y n := by
  constructor
  · rintro ⟨_,p,hp,he⟩
    exact ⟨p,hp,equip.mp (he.sym Z)⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨nw,p,hp,(equip.mpr he).sym Z⟩

theorem add (nw : n ∈ₘ w) : Add w x y n ↔ IU844.NAdd x y n := by
  constructor
  · rintro ⟨_,s,t,ds,un,es,et⟩
    exact ⟨s,t,ds,un,equip.mp es,equip.mp et⟩
  · rintro ⟨s,t,ds,un,es,et⟩
    exact ⟨nw,s,t,ds,un,equip.mpr es,equip.mpr et⟩

end IU845.Join
