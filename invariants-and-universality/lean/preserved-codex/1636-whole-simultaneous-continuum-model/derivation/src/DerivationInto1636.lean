import DerivationGenerate1636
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
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

structure Into (V : ZFCModel.{0}) (Y d H f : V.obj) (b : V.obj → V.obj → V.obj) : Prop where
  map : V.Map f Y (hard V H)
  inj : V.InjOn f Y
  zero : V.ev f d = arg V H
  hom : ∀ ⦃x y⦄, V.mem x Y → V.mem y Y →
    V.ev f (b x y) = bracket V H (V.ev f x) (V.ev f y)

theorem as_ring (a : Derivation.Family V.toSets U) (h : V.mem H U) :
    ∃ R' : Ring V, H = R'.code ∧ V.AtMost R'.space V.omegaTwo := by
  obtain ⟨X,P,o,I,M,e,g,b⟩ := a _ h
  exact ⟨ringOf g,e,b⟩

theorem family_lie {P : V.obj} (a : Derivation.Family V.toSets U) (h : V.mem (datum V X P o M) U) :
    ∃ I, Lie V.toSets X P o I M := by
  obtain ⟨Y,Q,d,J,N,e,g,_⟩ := a _ h
  obtain ⟨s,t⟩ := ordered_inj (M:=V) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) s
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) t
  exact ⟨J,g⟩

theorem into {P Q : V.obj} {b : V.obj → V.obj → V.obj}
    (a : Lie V.toSets Y P d I M) (c : Represents V Y M b)
    (w : Lie V.toSets X Q o J N) (e : Embedding V.toSets Y P M X Q N) :
    ∃ f, Into V Y d (datum V X Q o N) f b := by
  obtain ⟨f,h,j,p⟩ := e
  let G := Conjugation.group w.1
  let t : Point G := ⟨V.app f d,(h.2 _ a.1.2.2.1).1⟩
  have z : t = t * t := by
    apply Point.ext
    have u := (p _ _ a.1.2.2.1 a.1.2.2.1).1
    rw [(a.1.2.2.2.2.1 _ a.1.2.2.1).1] at u
    exact u
  have r : (1 : Point G) = t := mul_left_cancel ((mul_one t).trans z)
  refine ⟨f,?_,j,?_,?_⟩
  · simpa only [hard,datum,π₀_pair] using h
  · simp only [arg,datum,π₀_pair,π₁_pair,ev_map h a.1.2.2.1]
    exact congrArg Point.v r.symm
  intro x y l m
  simp only [bracket,res,datum,π₁_pair]
  rw [ev_map h (c.closed l m),←c.same l m,ev_map (table_map.mp w.2.2.1)
    (pair_mem (ev_mem h l) (ev_mem h m)),ev_map h l,ev_map h m]
  exact (p x y l m).2

end Derivation
end Interval
end IU1636.Relative
