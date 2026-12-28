import FragSelect
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

variable {o Q B₀ s J L K t : V.obj} {W : Stock V}

/-- Both orientations keep the actual extra commitments. The enlarged upper
hand contains every old commitment and only the smaller hand is tested. -/
theorem merged :
    Compare V V.omega (C V) a s (V.sUnion (V.pair J K)) t K ↔
    Compare V V.omega (C V) a s K t K :=
  ⟨fun h => ⟨h.1,fun _ m => m,h.2.2⟩,fun h =>
    ⟨h.1,fun _ m => (union_iff _ _ _ _).mpr (.inr m),h.2.2⟩⟩

def Defeat (V : ZFCModel.{0}) (o c Q a B₀ s J L : V.obj) :=
  (∃ q, V.mem q Q ∧ q = V.ordered s J) ∧ V.Map L J c ∧
  (∀ x, V.mem x J → ∀ y, V.atPair a x y → V.atPair L x y) ∧
  ∀ t K p, V.mem p B₀ → p = V.ordered t K →
    ¬ (Compare V o c a s K t K ∨ Compare V o c L t J s J)

theorem dDefeat (V : ZFCModel.{0}) (o c Q a B₀ s J L : Nat) :
    V.D (fun e => Defeat V (e o) (e c) (e Q) (e a) (e B₀) (e s) (e J) (e L)) := by
  unfold Defeat
  repeat first | apply dCompare | apply D.graph | apply D.orderedEq | apply D.atPair
               | apply D.atom | apply D.both | apply D.either | apply D.neg | apply D.imp
               | apply D.every | apply D.some

theorem defeat (W : Stock V) :
    Defeat V V.omega (C V) W.Q a B₀ s J L ↔
    Cross.Packet W a s J L ∧ ∀ t K, V.mem (V.ordered t K) B₀ →
    ¬ (Compare V V.omega (C V) a s (V.sUnion (V.pair J K)) t K ∨
       Compare V V.omega (C V) L t (V.sUnion (V.pair K J)) s J) := by
  constructor
  · rintro ⟨⟨_,h,rfl⟩,m,u,k⟩
    refine ⟨⟨(stock_pair _ _ _).mp h,m,fun _ b _ v => map_at m (u _ b _ v)⟩,?_⟩
    exact fun t K e w => k t K _ e rfl (w.imp merged.mp merged.mp)
  rintro ⟨⟨h,m,u⟩,k⟩
  refine ⟨⟨_,(stock_pair _ _ _).mpr h,rfl⟩,m,?_,?_⟩
  · intro i b j v
    have r := (m.2 _ b).2
    rw [u _ b _ v] at r
    exact r
  rintro t K _ e rfl w
  exact k t K e (w.imp merged.mpr merged.mpr)

theorem failure (W : Stock V) :
    Cross.Failure W a B₀ ↔ ∃ s J L, Defeat V V.omega (C V) W.Q a B₀ s J L :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => (defeat W).symm

end IU13B2.Dyadic.Fragment
