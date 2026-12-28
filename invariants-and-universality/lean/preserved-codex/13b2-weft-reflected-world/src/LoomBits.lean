import LoomRoster
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment
def Settles (V : ZFCModel.{0}) (P N i a : V.obj) :=
  Support V P N a i ∨ ∀ t, V.mem t P → V.atPair N i t → FirstTrace.Clash V a t

def Turn (V : ZFCModel.{0}) (P N x y : V.obj) :=
  ∃ i j a b, x = V.ordered i a ∧ y = V.ordered j b ∧ j = V.succ i ∧ V.sub a b ∧ Settles V P N i b

def BitCuts (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ P N, V.mem P U → V.mem N U →
    (∀ K, V.mem K U → ∃ L, V.mem L U ∧ V.Rel K K L (Turn V P N)) ∧
    (∃ B, V.mem B U ∧ ∀ a, V.mem a B ↔ V.mem a P ∧ ∀ i, V.mem i V.omega → Settles V P N i a)

theorem regular_bits (h : Universe V k d H) : BitCuts V H := by
  intro P N p _
  constructor
  · intro K a
    obtain ⟨_,t⟩ := V.cartesian K K
    obtain ⟨_,u⟩ := V.relate K K (push P (V.env N))
      (fun s => Turn V (s 2) (s 3) (s 0) (s 1))
      (by unfold Turn Settles Support FirstTrace.Clash FirstTrace.Witness; sets16410)
    exact ⟨_,h.subset (small_product h a a t) (fun _ i => (t _).mpr (u.1 _ i)),u⟩
  obtain ⟨_,u⟩ := V.cut P (push P (push N (V.env V.omega)))
    (fun s => ∀ i, V.mem i (s 3) → Settles V (s 1) (s 2) i (s 0))
    (by unfold Settles Support FirstTrace.Clash FirstTrace.Witness; int16410)
  exact ⟨_,h.subset p (fun _ i => ((u _).mp i).1),u⟩

theorem choose_turn (o : Basis V U) (c : BitCuts V U) (r : FirstTrace.Roster V U X P)
    (n : V.mem N U) (h : V.mem K U) (y : V.Product V.omega P K) :
    ∃ f, V.mem f U ∧ V.Map f K K ∧ ∀ z, V.mem z K → Turn V P N z (V.app f z) := by
  obtain ⟨_,e,b⟩ := (c _ _ r.order n).1 _ h
  obtain ⟨f,i,g,d⟩ := o.choice h e (by
    intro x l
    obtain ⟨i,a,j,z,rfl⟩ := (y _).mp l
    have next (v) (m : V.mem v P) (u : V.sub a v) (k : Settles V P N i v) :=
      (b.2 _ _ l ((product_entry y _ _).mpr ⟨V.laws.infinity.1.2 _ j,m⟩)).mpr
        ⟨_,_,_,_,rfl,rfl,rfl,u,k⟩
    by_cases t : ∀ p, V.mem p P → V.atPair N i p → FirstTrace.Clash V a p
    · have d := next a z (refl _) (.inr t)
      exact ⟨_,(product_entry y _ _).mpr ⟨V.laws.infinity.1.2 _ j,z⟩,d⟩
    push Not at t
    obtain ⟨p,h,d,t⟩ := t
    obtain ⟨_,a₀,p₀⟩ := graph_union (r.ok z) (r.ok h) t
    have v := r.union_mem z h t
    exact ⟨_,(product_entry y _ _).mpr ⟨V.laws.infinity.1.2 _ j,v⟩,
      next _ v a₀.2.2 (.inl ⟨_,h,d,p₀.2.2⟩)⟩)
  exact ⟨_,i,g,fun _ l => (b.2 _ _ l (g.2 _ l).1).mp (d _ l)⟩

end IU13B2.Dyadic.InternalTree.Loom
