import QuadraticPieces1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}

def Kills (P Q : Space s) (I B x : V.obj) (α : V.obj → V.obj) (U : V.obj) :=
  ∀ W, V.sub W U → ∀ y, Piece P I B x W y → α y = Q.O

theorem Kills.union (a : Axes P I f) (l : Linear P Q α)
    (h : Kills P Q I B x α U) (k : Kills P Q I B x α W) :
    Kills P Q I B x α (join V U W) := by
  intro D d y p
  obtain ⟨H,u⟩ := V.defineSet D (fun z => V.mem z U) (by cells1634)
  obtain ⟨J,v⟩ := V.defineSet D (fun z => ¬V.mem z U) (by cells1634)
  have hw : V.sub J W := by
    intro z m
    obtain ⟨c,n⟩ := (v _).mp m
    exact ((join_iff V _ _ _).mp (d _ c)).resolve_left n
  obtain ⟨b,q⟩ := piece a B H p.1
  obtain ⟨c,r⟩ := piece a B J p.1
  have t : Piece P I B x H b :=
    ⟨q.1,fun _ m => ⟨fun z => ((q.2 _ m).1 z).trans ((p.2 _ m).1 ((u _).mp z).1),(q.2 _ m).2⟩⟩
  have e : Piece P I B x J c :=
    ⟨r.1,fun _ m => ⟨fun z => ((r.2 _ m).1 z).trans ((p.2 _ m).1 ((v _).mp z).1),(r.2 _ m).2⟩⟩
  have w : y = P.plus b c := by
    apply ev_ext (a.maps p.1) (a.maps (P.add q.1 r.1))
    intro i m
    rw [read_add a m q.1 r.1]
    by_cases g : V.mem (V.ev B i) D
    · by_cases n : V.mem (V.ev B i) U
      · rw [(q.2 _ m).1 ((u _).mpr ⟨g,n⟩),(r.2 _ m).2 (fun z => ((v _).mp z).2 n)]
        exact ((line s).right (typed a m p.1)).symm
      rw [(r.2 _ m).1 ((v _).mpr ⟨g,n⟩),(q.2 _ m).2 (fun z => n ((u _).mp z).2)]
      exact ((line s).left (typed a m p.1)).symm
    rw [(p.2 _ m).2 g,(q.2 _ m).2 (fun z => g ((u _).mp z).1),
      (r.2 _ m).2 (fun z => g ((v _).mp z).1)]
    exact ((line s).right (line s).zero).symm
  rw [w,l.add q.1 r.1,h _ (fun _ m => ((u _).mp m).2) _ t,k _ hw _ e,Q.right Q.zero]

theorem Kills.singleton (a : Axes P I f) (l : Linear P Q α) 
    (e : ∀ y, Piece P I B x (V.singleton (V.ev B i)) y → α y = Q.O) :
    Kills P Q I B x α (V.singleton (V.ev B i)) := by
  intro U u y p
  by_cases h : V.mem (V.ev B i) U
  · have w : U = V.singleton (V.ev B i) := by
      apply V.laws.ext
      intro z
      refine ⟨u _,fun n => ?_⟩
      obtain rfl := (V.singleton_iff_mem _ _).mp n
      exact h
    subst U
    exact e _ p
  have w := p.empty a (by
    intro z _ n
    have q := (V.singleton_iff_mem _ _).mp (u _ n)
    exact h (q ▸ n))
  rw [w,l.zero]

end Quadratic
end Interval
end IU1636.Relative
