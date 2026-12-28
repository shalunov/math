import InterpolationGround1636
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

theorem product_space (T : Space s) (I : V.obj) : ∃ P : Space s,
    (∀ x, V.mem x P.X ↔ V.Map x I T.X) ∧
    ∀ i, V.mem i I → Linear P T (fun x => V.ev x i) := by
  obtain ⟨Z,w⟩ := V.map_space I T.X
  let O := vec V I (fun _ => T.O)
  let U := powerOp V I T.plus
  let D := fun a x => vec V I (fun t => T.scale a (V.ev x t))
  have t (a x) : InternalFn V (fun i => T.scale a (V.ev x i)) :=
    fun c => T.ds (DF.const _ _) ((DF.const _ _).ev c)
  have dd : Binary V D := by
    intro _ _ f g a b
    exact vectorsDF (φ:=fun z i => T.scale (f z) (V.ev (g z) i)) (fun _ => t _ _)
      (T.ds a.up.up (b.up.up.ev (DF.here _)))
  have z : V.mem O Z := (w _).mpr (vector (fun _ => DF.const _ _) fun _ _ => T.zero)
  have u : OnSet V Z U := powerClosed T.dp T.add w
  have d {a x} (p : V.mem a s.base) (q : V.mem x Z) : V.mem (D a x) Z :=
    (w _).mpr (vector (t _ _) fun _ h => T.smul p (ev_mem ((w _).mp q) h))
  have co {x i} (p : V.mem x Z) (q : V.mem i I) := ev_mem ((w _).mp p) q
  have ro {i} (p : V.mem i I) : V.ev O i = T.O :=
    read (α:=fun _ => T.O) (fun _ => DF.const _ _) (fun _ _ => T.zero) p
  have ru {x y i} (p : V.mem x Z) (q : V.mem y Z) (a : V.mem i I) :
      V.ev (U x y) i = T.plus (V.ev x i) (V.ev y i) :=
    powerVal T.dp T.add ((w _).mp p) ((w _).mp q) a
  have rd {b x i} (p : V.mem b s.base) (q : V.mem x Z) (a : V.mem i I) :
      V.ev (D b x) i = T.scale b (V.ev x i) :=
    read (t _ _) (fun _ h => T.smul p (co q h)) a
  have eq {x y} (p : V.mem x Z) (q : V.mem y Z) := ev_ext ((w _).mp p) ((w _).mp q)
  refine ⟨⟨Z,O,U,D,powerBin T.dp I,dd,z,u,fun _ _ => d,?_,?_,?_,?_,?_,?_,?_,?_⟩,w,
    fun _ i => ⟨fun f => f.ev (DF.const _ _),fun _ a => co a i,ro i,fun _ _ a b => ru a b i,
      fun _ _ a b => rd a b i⟩⟩
  · intro x y v a b c
    apply eq (u (u a b) c) (u a (u b c))
    intro i h
    rw [ru (u a b) c h,ru a b h,ru a (u b c) h,ru b c h,T.assoc (co a h) (co b h) (co c h)]
  · intro x y a b
    apply eq (u a b) (u b a)
    intro i h
    rw [ru a b h,ru b a h,T.comm (co a h) (co b h)]
  · intro x a
    apply eq (u a z) a
    intro i h
    rw [ru a z h,ro h,T.right (co a h)]
  · intro x a
    obtain ⟨k,l,g⟩ := s.neg s.one
    refine ⟨_,d l a,eq (u a (d l a)) z ?_⟩
    intro i h
    rw [ru a (d l a) h,rd l a h,ro h]
    have c := T.sum s.one l (co a h)
    rwa [g,T.zs (co a h),T.unit (co a h),eq_comm] at c
  · intro x a
    apply eq (d s.one a) a
    intro i h
    rw [rd s.one a h,T.unit (co a h)]
  · intro x y v a b c
    apply eq (d (s.times a b) c) (d a (d b c))
    intro i h
    rw [rd (s.times a b) c h,rd a (d b c) h,rd b c h,T.prod a b (co c h)]
  · intro x y v a b c
    apply eq (d (s.plus a b) c) (u (d a c) (d b c))
    intro i h
    rw [rd (s.plus a b) c h,ru (d a c) (d b c) h,rd a c h,rd b c h,T.sum a b (co c h)]
  intro x y v a b c
  apply eq (d a (u b c)) (u (d a b) (d a c))
  intro i h
  rw [rd a (u b c) h,ru b c h,ru (d a b) (d a c) h,rd a b h,rd a c h,T.dist a (co b h) (co c h)]

end Interpolation
end Interval
end IU1636.Relative
