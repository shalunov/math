import SummandsEncode1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Summands
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H} {A' : Alphabet V} {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}

theorem realize_output (s : Realization P₃)
    (a : ∀ G : GroupCode V, Abelian G → V.AtMost G.carrier (V.power V.omega) →
      ∃ f, IU16410.Embedding G D' f) : Discrete.Accepts V.toSets s.R s.M := by
  intro Y N p J y b
  obtain ⟨f,m,j⟩ := a (Conjugation.group y.1) (Discrete.abelian y) b
  have i : Function.Injective (Arrow.ofMap m).val := fun x z h =>
    Point.ext (j _ _ x.mem z.mem (congrArg Point.v h))
  obtain ⟨g,v,_⟩ := into s (Arrow.ofMap m) i
  exact ⟨g,v⟩

theorem change_output (v : Linear V.toSets X M Y N D T f) (p : Into V.toSets D T U E g)
    (a : Conjugation.GroupOn V.toSets X M i I) (b : Conjugation.GroupOn V.toSets Y N j J) :
    ∃ h, Linear V.toSets X M Y N U E h ∧
      ∀ x y, V.mem x X → V.mem y Y → V.productAt h x y = V.app g (V.productAt f x y) := by
  obtain ⟨⟨B,k,l⟩,t,r⟩ := v
  obtain ⟨h,m,z⟩ := V.func B U (fun x => V.ev g (V.ev f x)) (by cells1634)
    (fun _ e => ev_mem p.1 (ev_mem l e))
  have w (x y) (u : V.mem x X) (v : V.mem y Y) :
      V.productAt h x y = V.app g (V.productAt f x y) := by
    have d := pair_of k u v
    unfold Sets.productAt
    rw [←ev_map m d,z _ d,ev_map l d,ev_map p.1 (l.2 _ d).1]
  obtain ⟨_,k₁,m₁⟩ := a.1
  obtain ⟨_,k₂,m₂⟩ := b.1
  refine ⟨h,⟨⟨_,k,m⟩,?_,?_⟩,w⟩
  · intro x y z e d c
    erw [w _ _ (m₁.2 _ (pair_of k₁ e d)).1 c,t _ _ _ e d c,w _ _ e c,w _ _ d c]
    exact p.2.2 _ _ (l.2 _ (pair_of k e c)).1 (l.2 _ (pair_of k d c)).1
  intro x y z e d c
  erw [w _ _ e (m₂.2 _ (pair_of k₂ d c)).1,r _ _ _ e d c,w _ _ e d,w _ _ e c]
  exact p.2.2 _ _ (l.2 _ (pair_of k e d)).1 (l.2 _ (pair_of k e c)).1

def General (V : Sets.{0}) (X M D T w : V.obj) :=
  ∀ Y N i I Z L j J U E p K f,
    Discrete.AbelianOn V Y N i I → Discrete.AbelianOn V Z L j J → Discrete.AbelianOn V U E p K →
    Killed V Y N i → Killed V Z L j → V.AtMost Y (V.power V.omega) →
    V.AtMost Z (V.power V.omega) → V.AtMost U (V.power V.omega) → Linear V Y N Z L U E f →
    ∃ q r s, Into V Y N X M q ∧ Into V Z L X M r ∧ Into V U E D T s ∧
      ∀ x y, V.mem x Y → V.mem y Z →
        V.productAt w (V.app q x) (V.app r y) = V.app s (V.productAt f x y)

theorem general (a : Discrete.Accepts V.toSets D T) (b : All V.toSets X M D T w) :
    General V.toSets X M D T w := by
  intro Y N i I Z L j J U E p K f u v t c d h k l m
  obtain ⟨s,e⟩ := a _ _ _ _ t l
  obtain ⟨g,n,o⟩ := change_output m (g:=s) e u.1 v.1
  obtain ⟨q,r,y,z,x⟩ := b _ _ _ _ _ _ _ _ g u v c d h k n
  exact ⟨q,r,s,y,z,e,fun _ _ i j => (x _ _ i j).trans (o _ _ i j)⟩

end Summands
end Interval
end IU1636.Relative
