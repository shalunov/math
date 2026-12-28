import InterpolationExtend1636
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

def Sub (P : Space s) (U : V.obj) :=
  V.sub U P.X ∧ V.mem P.O U ∧ OnSet V U P.plus ∧
  ∀ a x, V.mem a s.base → V.mem x U → V.mem (P.scale a x) U

theorem subDP (P : Space s) {c : 𝒳 → V.obj} (d : DF 𝒞 c) :
    DP 𝒞 (fun u => Sub P (c u)) := by
  unfold Sub OnSet
  refine (DP.sub d (DF.const _ _)).both ((DP.mem (DF.const _ _) d).both ?_)
  apply DP.both
  · apply DP.every; apply DP.every
    exact (DP.mem DF.here1 d.up.up).imp ((DP.mem (DF.here _) d.up.up).imp
      (DP.mem (P.dp DF.here1 (DF.here _)) d.up.up))
  apply DP.every; apply DP.every
  exact (DP.mem DF.here1 (DF.const _ _)).imp ((DP.mem (DF.here _) d.up.up).imp
    (DP.mem (P.ds DF.here1 (DF.here _)) d.up.up))

def Seeds (V : ZFCModel.{0}) (J f g i : V.obj) (ρ : V.obj → V.obj → Prop) :=
  ∀ j, V.mem j i → V.mem j J → ρ (V.ev f j) (V.ev g j)

def Hull (P Q : Space s) (J f g i x y : V.obj) :=
  ∀ r, Stable P Q (V.atPair r) → Seeds V J f g i (V.atPair r) → V.atPair r x y

theorem hullDP (P Q : Space s) (J f g : V.obj) {c d e : 𝒳 → V.obj}
    (h : DF 𝒞 c) (a : DF 𝒞 d) (b : DF 𝒞 e) :
    DP 𝒞 (fun t => Hull P Q J f g (c t) (d t) (e t)) := by
  unfold Hull Seeds
  apply DP.every
  apply DP.imp (stableDP P Q (DF.here _))
  apply DP.imp _ (DP.atPair (DF.here _) a.up b.up)
  apply DP.every
  exact (DP.mem (DF.here _) h.up.up).imp ((DP.mem (DF.here _) (DF.const _ _)).imp
    (DP.atPair DF.here1 ((DF.const _ _).ev (DF.here _)) ((DF.const _ _).ev (DF.here _))))

theorem Hull.le (d : Internal2 V ρ) (a : Stable P Q ρ) (b : Seeds V J f g i ρ)
    (p : Hull P Q J f g i x y) : ρ x y := by
  obtain ⟨r,m⟩ := a.code d
  subst ρ
  exact p _ a b

theorem Hull.mono (d : V.sub i j) (p : Hull P Q J f g i x y) : Hull P Q J f g j x y :=
  fun r a b => p r a fun _ m k => b _ (d _ m) k

theorem Hull.seeds (P Q : Space s) (J f g i : V.obj) : Seeds V J f g i (Hull P Q J f g i) :=
  fun j m n _ _ b => b j m n

theorem Hull.stable (P Q : Space s) {i : V.obj} (a : V.Map f I P.X) (b : V.Map g J Q.X)
    (t : V.sub J I) : Stable P Q (Hull P Q J f g i) := by
  refine ⟨?_,fun _ h _ => h.2.1,fun _ _ _ _ h k r d e => d.2.2.1 _ _ _ _ (h r d e) (k r d e),
    fun _ _ _ h k r d e => d.2.2.2 _ _ _ h (k r d e)⟩
  intro x y p
  have all : Stable P Q (fun x y => V.mem x P.X ∧ V.mem y Q.X) :=
    ⟨fun _ _ h => h,⟨P.zero,Q.zero⟩,
    fun _ _ _ _ h k => ⟨P.add h.1 k.1,Q.add h.2 k.2⟩,
    fun _ _ _ h k => ⟨P.smul h k.1,Q.smul h k.2⟩⟩
  exact Hull.le (fun u v => (DP.mem u (DF.const _ _)).both (DP.mem v (DF.const _ _))) all
    (fun _ _ h => ⟨ev_mem a (t _ h),ev_mem b h⟩) p

end Interpolation
end Interval
end IU1636.Relative
