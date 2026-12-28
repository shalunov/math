import NilPlacement1636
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
namespace Nil
open Multiplication Language
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

theorem Labeling.kept (s : Labeling V X o M F I L R) (h : Object V E X o M) (l : Law V E)
    (a : V.mem x X) (b : V.mem y X) (ne : op V M x y ≠ o) :
    Keep V E F (place V X M I L R x) (place V X M I L R y) := by
  have p : ¬ InRange V X M x := by
    rintro ⟨_,_,u,w,rfl⟩
    exact ne (l _ _ _ h u w b)
  have q : ¬ InRange V X M y := by
    rintro ⟨_,_,u,w,rfl⟩
    exact ne ((h.assoc a u w).symm.trans (l _ _ _ h a u w))
  refine ⟨(live _ _ _ _ _ _ _).mpr p,(live _ _ _ _ _ _ _).mpr q,fun t => ne (t _ _ _ h _ _ a b),?_,?_⟩
  · intro t e
    obtain rfl := s.inj_place a b e
    exact ne (t _ _ _ h _ a)
  intro c
  rw [s.raw_at a b p q,s.raw_at b a q p,c _ _ _ h _ _ a b]

theorem Labeling.hom (s : Labeling V X o M F I L R) (h : Object V E X o M) (l : Law V E)
    (a : V.mem x X) (b : V.mem y X) :
    place V X M I L R (op V M x y) =
      host V E F (place V X M I L R x) (place V X M I L R y) := by
  have u : InRange V X M (op V M x y) := ⟨_,_,a,b,rfl⟩
  rw [place,ite_eq_left u,host]
  split
  · rename_i c
    rw [s.raw_at a b ((live _ _ _ _ _ _ _).mp c.1) ((live _ _ _ _ _ _ _).mp c.2.1)]
  rename_i c
  have e : op V M x y = o := by
    by_contra ne
    exact c (s.kept h l a b ne)
  rw [e,s.zero]

def Includes (V : Sets.{0}) (X M o Y N d : V.obj) :=
  ∃ f, V.Map f X Y ∧ V.InjOn f X ∧ V.app f o = d ∧
    ∀ x y, V.mem x X → V.mem y X →
      V.app f (V.productAt M x y) = V.productAt N (V.app f x) (V.app f y)

theorem embedding (l : Law V E) (b : V.Product V.omegaTwo V.omegaTwo B)
    (d : Palette.Universal V B V.omegaTwo F) (n : Object V E (Carrier V) (base V) N)
    (w : Presents V E F N) (h : Object V E X o M) (u : V.AtMost X V.omegaTwo) :
    Includes V.toSets X M o (Carrier V) N (base V) := by
  obtain ⟨I,L,R,s⟩ := label b d h.closed u h.zero.1
  obtain ⟨f,g,e⟩ := V.func X (Carrier V) _ (placeDF V X M I L R) (fun _ p => s.mem p)
  have k (x) (a : V.mem x X) := (ev_map g a).symm.trans (e _ a)
  refine ⟨f,g,?_,(k _ h.zero.1).trans (s.origin h),?_⟩
  · intro x y a t p
    rw [k x a,k y t] at p
    exact s.inj_place a t p
  intro x y a t
  rw [(represents h.table).same a t,k _ (h.closed a t),k _ a,k _ t,
    (represents n.table).same (s.mem a) (s.mem t),w (s.mem a) (s.mem t)]
  exact s.hom h l a t

end Nil
end Interval
end IU1636.Relative
