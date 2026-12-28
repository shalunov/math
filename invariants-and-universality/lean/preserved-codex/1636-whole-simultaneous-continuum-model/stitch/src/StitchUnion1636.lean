import StitchClosure1636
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
namespace Stitch
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}

theorem union_closure (d : Formula F') (h : Line V L)
    (t : Closure F' (CodeGraph G H (V.sUnion L)) x' u') :
    ∃ i, V.mem i L ∧ Closure F' (CodeGraph G H i) x' u' := by
  let R := fun i => Closure F' (CodeGraph G H i)
  let S (x y) := ∃ i, V.mem i L ∧ R i x y
  have s : Formula S := by
    intro _ _ _ _ a b
    apply DP.some
    apply DP.both (DP.mem (DF.here _) (DF.const _ _))
    apply varying (R:=fun z => CodeGraph G H z.2) d _ a.up b.up
    unfold CodeGraph
    expo1636
  have mono {i j} (b : V.sub i j) : Below (R i) (R j) :=
    Closure.mono (fun _ _ a => b _ a)
  have p (i) : Plane (R i) := Closure.plane _ _
  obtain ⟨k,e⟩ := h.1
  have m : Plane S := by
    refine ⟨⟨_,e,(p k).1⟩,?_,?_⟩
    · rintro x y z w ⟨i,a,l⟩ ⟨j,b,r⟩
      rcases h.2 i j a b with c|c
      · exact ⟨j,b,(p j).2.1 _ _ _ _ (mono c _ _ l) r⟩
      exact ⟨i,a,(p i).2.1 _ _ _ _ l (mono c _ _ r)⟩
    rintro x y ⟨i,a,l⟩
    exact ⟨_,a,(p i).2.2 _ _ l⟩
  refine Closure.le s m (fun _ _ a => ⟨k,e,Closure.base a⟩) ?_ _ _ t
  intro x y b
  obtain ⟨i,a,u⟩ := (V.laws.union_spec _ _).mp b
  exact ⟨_,a,Closure.seed u⟩

def Functional (F : Point G → Point H → Prop) (i : V.obj) :=
  Single (Closure F (CodeGraph G H i))

theorem functionalDP (d : Formula F') : DP (singleC V) (Functional F') := by
  unfold Functional Single
  apply IU16410.DP.allG
  apply DP.imp _ (by expo1636)
  apply varying (R:=fun z => CodeGraph G H z.1) d _ (DG.const _ _) (DG.read (DF.here _))
  unfold CodeGraph
  expo1636

theorem maximal (d : Formula F') (p : Plane F') (j : Single F') (b : Formula S') :
    ∃ R, Formula R ∧ Below R S' ∧ Single (Closure F' R) ∧
      ∀ T, Formula T → Below T S' → Single (Closure F' T) → Below R T → Below T R := by
  obtain ⟨Y,g,rfl⟩ := b.encode
  have a : Functional F' V.empty := fun _ h =>
    j _ (Closure.le d p (fun _ _ e => e) (fun _ _ l => (V.laws.empty_spec _ l).elim) _ _ h)
  obtain ⟨I,w,u,e⟩ := internal_maximal Y (functionalDP d) a (by
    intro L l k y t
    obtain ⟨i,m,v⟩ := union_closure d l t
    exact (k i m).2 y v)
  refine ⟨_,code_formula G H I,fun _ _ v => w _ v,u,?_⟩
  have sub {A B} (q : V.sub A (cross V G.carrier H.carrier))
      (c : Below (CodeGraph G H A) (CodeGraph G H B)) : V.sub A B := by
    intro z l
    obtain ⟨x,y,hx,hy,rfl⟩ := (cross_spec V _ _ _).mp (q _ l)
    exact c ⟨_,hx⟩ ⟨_,hy⟩ l
  intro T t r y s
  obtain ⟨J,b,rfl⟩ := t.encode
  exact fun _ _ h => e J (sub b r) y (sub (fun _ z => g _ (w _ z)) s) _ h
end Stitch
end Interval
end IU1636.Relative
