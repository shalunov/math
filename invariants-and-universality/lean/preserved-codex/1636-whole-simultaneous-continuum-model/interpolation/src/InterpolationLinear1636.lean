import InterpolationPivots1636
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

structure Linear (P Q : Space s) (α : V.obj → V.obj) : Prop where
  df : InternalFn V α
  into : ∀ ⦃x⦄, V.mem x P.X → V.mem (α x) Q.X
  zero : α P.O = Q.O
  add : ∀ ⦃x y⦄, V.mem x P.X → V.mem y P.X → α (P.plus x y) = Q.plus (α x) (α y)
  smul : ∀ ⦃a x⦄, V.mem a s.base → V.mem x P.X → α (P.scale a x) = Q.scale a (α x)

theorem domain (d : Internal2 V ρ) (h : Stable P Q ρ)
    (m : Spans P J f) (b : Seeds V J f g I ρ) (l : V.sub J I) :
    ∀ x, V.mem x P.X → ∃ y, V.mem y Q.X ∧ ρ x y := by
  obtain ⟨U,t⟩ := V.defineSet P.X (fun x => ∃ y, ρ x y) (DP.some (d (DF.input _).up (DF.here _)))
  have e {x y} (p : ρ x y) : V.mem x U := (t _).mpr ⟨(h.1 _ _ p).1,y,p⟩
  have p : Sub P U := by
    refine ⟨fun _ k => ((t _).mp k).1,e h.2.1,?_,?_⟩
    · intro x y a c
      obtain ⟨_,v,u⟩ := (t _).mp a
      obtain ⟨_,z,w⟩ := (t _).mp c
      exact e (h.2.2.1 x v y z u w)
    intro a x k c
    obtain ⟨_,v,u⟩ := (t _).mp c
    exact e (h.2.2.2 a x v k u)
  intro x a
  obtain ⟨_,y,r⟩ := (t _).mp (m _ p (fun j k => e (b j (l _ k) k)) _ a)
  exact ⟨y,(h.1 _ _ r).2,r⟩

theorem graph_map (d : Internal2 V ρ) (h : Stable P Q ρ) (n : Safe P Q ρ)
    (t : ∀ x, V.mem x P.X → ∃ y, V.mem y Q.X ∧ ρ x y) :
    ∃ r, V.Map r P.X Q.X ∧ Linear P Q (V.ev r) ∧ ∀ x y, ρ x y → V.ev r x = y := by
  obtain ⟨U,w⟩ := V.defineRel P.X Q.X ρ (d DF.here1 (DF.here _))
  obtain ⟨r,c,u⟩ := select w t
  have q {x} (m : V.mem x P.X) : ρ x (V.ev r x) := by rw [ev_map c m]; exact u _ m
  have v (x y) (m : ρ x y) := n.unique h (q (h.1 _ _ m).1) m
  refine ⟨r,c,⟨fun a => (DF.const _ _).ev a,fun _ m => ev_mem c m,v _ _ h.2.1,?_,?_⟩,v⟩
  · exact fun _ _ a b => v _ _ (h.2.2.1 _ _ _ _ (q a) (q b))
  exact fun _ _ a b => v _ _ (h.2.2.2 _ _ _ a (q b))

structure Basis (P : Space s) (I J f : V.obj) : Prop where
  ord : V.Ordinal I
  vecs : V.Map f I P.X
  sub : V.sub J I
  independent : ∀ i, V.mem i J → Pivot P f i
  spans : Spans P J f

theorem Basis.interpolate (a : Basis P I J f) (b : V.Map g J Q.X) :
    ∃ r, V.Map r P.X Q.X ∧ Linear P Q (V.ev r) ∧ ∀ i, V.mem i J → V.ev r (V.ev f i) = V.ev g i := by
  have d : Internal2 V (Hull P Q J f g I) := hullDP P Q J f g (DF.const _ _)
  have h := Hull.stable (i:=I) P Q a.vecs b a.sub
  have n := safe_hull a.ord a.vecs b a.sub a.independent
  have e := Hull.seeds P Q J f g I
  obtain ⟨r,u,c,w⟩ := graph_map d h n (domain d h a.spans e a.sub)
  exact ⟨r,u,c,fun _ m => w _ _ (e _ (a.sub _ m) m)⟩

theorem basis_of_cover (o : V.Ordinal I) (m : V.Map f I P.X)
    (p : ∀ x, V.mem x P.X → ∃ i, V.mem i I ∧ V.ev f i = x) :
    ∃ J, Basis P I J f ∧ ∀ i, V.mem i J ↔ V.mem i I ∧ Pivot P f i := by
  obtain ⟨J,t⟩ := pivots P f I
  refine ⟨J,⟨o,m,fun _ h => ((t _).mp h).1,fun _ h => ((t _).mp h).2,?_⟩,t⟩
  intro U u w x h
  obtain ⟨i,l,rfl⟩ := p _ h
  exact pivot_span o t U u w i l

theorem basis (P : Space s) : ∃ I J f, Basis P I J f ∧ V.AtMost I P.X := by
  obtain ⟨I,o,e⟩ := V.laws.choice P.X
  obtain ⟨f,m,k,u⟩ := antisymm (sym_bound e) (IU16410.small_of_equinum e)
  obtain ⟨J,q,_⟩ := basis_of_cover (P:=P) o m (by
    intro x h
    obtain ⟨i,a,b⟩ := u _ h
    exact ⟨i,a,(ev_map m a).trans b⟩)
  exact ⟨I,J,f,q,f,m,k⟩

end Interpolation
end Interval
end IU1636.Relative
