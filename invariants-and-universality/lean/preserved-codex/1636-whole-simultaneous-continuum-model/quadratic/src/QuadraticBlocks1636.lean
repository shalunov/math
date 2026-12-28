import QuadraticUnion1636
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

theorem blocks (a : Axes P I f) (l : Linear P Q α) (m : V.mem x P.X) (B : V.obj)
    (h : ∀ i, V.mem i I → ∀ y, Piece P I B x (V.singleton (V.ev B i)) y → α y = Q.O) :
    α x = Q.O := by
  let r := fun z => ∃ U, Kills P Q I B x α U ∧ Supported s I B z U
  have d : DP (singleC V) r := by
    unfold r Kills Piece Supported
    cells1634
    apply l.df
    cells1634
  have z : r P.O := by
    refine ⟨V.empty,?_,fun _ g _ => read_zero a g⟩
    intro U u y p
    rw [p.empty a (fun _ _ n => V.laws.empty_spec _ (u _ n)),l.zero]
  have e : r x := by
    refine a.spans.ind d z ?_ ?_ ?_ m
    · rintro b c u v ⟨U,q,w⟩ ⟨W,k,t⟩
      refine ⟨_,q.union a l k,fun i j n => ?_⟩
      rw [read_add a j u v,w _ j (fun g => n ((join_iff V _ _ _).mpr (.inl g))),
        t _ j (fun g => n ((join_iff V _ _ _).mpr (.inr g)))]
      exact (line s).right (line s).zero
    · rintro k y u v ⟨U,q,w⟩
      refine ⟨_,q,fun i j n => ?_⟩
      rw [read_scale a j u v,w _ j n]
      exact (line s).sz u
    intro j g
    refine ⟨a.mem g,_,Kills.singleton a l (h j g),fun i k n => ?_⟩
    have ne : i ≠ j := by
      rintro rfl
      exact n ((V.singleton_iff_mem _ _).mpr rfl)
    rw [a.entry g k,dot,ite_eq_right ne]
  obtain ⟨U,q,w⟩ := e
  exact q U (fun _ e => e) _ ⟨m,fun i k => ⟨fun _ => rfl,w i k⟩⟩

theorem single_piece (a : Axes P I f) (m : V.mem x P.X) (k : V.mem i I)
    (p : Piece P I B x (V.singleton (V.ev B i)) y)
    (h : ∀ j, V.mem j I → V.ev B j = V.ev B i → j = i) :
    y = P.scale (V.ev x i) (V.ev f i) := by
  have v := typed a k m
  apply ev_ext (a.maps p.1) (a.maps (P.smul v (a.mem k)))
  intro j g
  rw [read_scale a g v (a.mem k),a.entry k g,dot]
  by_cases e : j = i
  · subst j
    rw [ite_eq_left rfl,(p.2 i k).1 ((V.singleton_iff_mem _ _).mpr rfl),line_scale v s.one]
    exact (s.ok.2.2.2.2.2.1 _ v).2.1.symm
  rw [ite_eq_right e,(p.2 _ g).2 (fun t => e (h _ g ((V.singleton_iff_mem _ _).mp t)))]
  exact ((line s).sz v).symm

end Quadratic
end Interval
end IU1636.Relative
