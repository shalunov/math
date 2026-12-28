import InterpolationLinear1636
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
namespace Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}

theorem Spans.ind (m : Spans P J f) {r : V.obj → Prop} (d : DP (singleC V) r)
    (z : r P.O) (a : ∀ ⦃x y⦄, V.mem x P.X → V.mem y P.X → r x → r y → r (P.plus x y))
    (b : ∀ ⦃u x⦄, V.mem u s.base → V.mem x P.X → r x → r (P.scale u x))
    (h : ∀ j, V.mem j J → V.mem (V.ev f j) P.X ∧ r (V.ev f j)) :
    ∀ ⦃x⦄, V.mem x P.X → r x := by
  obtain ⟨U,t⟩ := V.defineSet P.X r d
  have c : Sub P U := by
    refine ⟨fun _ k => ((t _).mp k).1,(t _).mpr ⟨P.zero,z⟩,?_,?_⟩
    · intro x y u v
      obtain ⟨i,j⟩ := (t _).mp u
      obtain ⟨k,l⟩ := (t _).mp v
      exact (t _).mpr ⟨P.add i k,a i k j l⟩
    intro u x k w
    obtain ⟨i,j⟩ := (t _).mp w
    exact (t _).mpr ⟨P.smul k i,b k i j⟩
  exact fun _ k => ((t _).mp (m U c (fun j u => (t _).mpr (h j u)) _ k)).2

theorem Basis.mem (a : Basis P I J f) (m : V.mem j J) : V.mem (V.ev f j) P.X :=
  ev_mem a.vecs (a.sub _ m)

theorem Basis.ext (a : Basis P I J f) (d : Linear P Q α) (e : Linear P Q β)
    (h : ∀ j, V.mem j J → α (V.ev f j) = β (V.ev f j)) :
    ∀ ⦃x⦄, V.mem x P.X → α x = β x := by
  refine a.spans.ind (r:=fun x => α x = β x) (DP.eq (d.df (DF.input _)) (e.df (DF.input _)))
    (d.zero.trans e.zero.symm) ?_ ?_ (fun _ m => ⟨a.mem m,h _ m⟩)
  · intro x y u v i j
    rw [d.add u v,e.add u v,i,j]
  intro x y u v i
  rw [d.smul u v,e.smul u v,i]

theorem Linear.id (P : Space s) : Linear P P (fun x => x) :=
  ⟨fun a => a,fun _ u => u,rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem Linear.constant (P Q : Space s) : Linear P Q (fun _ => Q.O) :=
  ⟨fun _ => DF.const _ _,fun _ _ => Q.zero,rfl,fun _ _ _ _ => (Q.right Q.zero).symm,
    fun _ _ h _ => (Q.sz h).symm⟩

theorem Linear.compose (a : Linear Q T' β) (b : Linear P Q α) : Linear P T' (fun x => β (α x)) where
  df := fun k => a.df (b.df k)
  into := fun _ x => a.into (b.into x)
  zero := by rw [b.zero,a.zero]
  add := by intro x y u v; rw [b.add u v,a.add (b.into u) (b.into v)]
  smul := by intro u x c k; rw [b.smul c k,a.smul c (b.into k)]

theorem Linear.sum (a : Linear P Q α) (b : Linear P Q β) :
    Linear P Q (fun x => Q.plus (α x) (β x)) where
  df := fun k => Q.dp (a.df k) (b.df k)
  into := fun _ x => Q.add (a.into x) (b.into x)
  zero := by rw [a.zero,b.zero,Q.right Q.zero]
  add := by
    intro x y u v
    rw [a.add u v,b.add u v,Q.mix (a.into u) (a.into v) (b.into u) (b.into v)]
  smul := by intro u x c k; rw [b.smul c k,a.smul c k,Q.dist c (a.into k) (b.into k)]

theorem Linear.scale (a : Linear P Q α) (h : V.mem k s.base) :
    Linear P Q (fun x => Q.scale k (α x)) where
  df := fun t => Q.ds (DF.const _ _) (a.df t)
  into := fun _ x => Q.smul h (a.into x)
  zero := by rw [a.zero,Q.sz h]
  add := by intro x y u v; rw [a.add u v,Q.dist h (a.into u) (a.into v)]
  smul := by
    intro u x c m
    rw [a.smul c m,←Q.prod h c (a.into m),←Q.prod c h (a.into m),
      show s.mul k u = s.mul u k from (s.ok.2.2.2.2.2.2.1 _ _ h c).2]

end Interpolation
end Interval
end IU1636.Relative
