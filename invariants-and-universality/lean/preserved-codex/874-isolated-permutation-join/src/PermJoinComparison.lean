import PermJoinOrdered
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

variable {T k : M.obj}

include z
/-- Given one concentrated old orbit and distinctness on a full set, all the
input symmetries can be read back. No uniform lift of the input action is a
hypothesis, even when the group is internally nonstandard finite. -/
theorem diagram_of_mode (hc : maps M M.omega M.two C) (dd : doubling M d)
    (ml : MachineLaws M C d) (hi : finite M I) (hj : finite M J)
    (ag : action M C I a G) (ah : action M C J b H)
    (hu : M.sub U I) (hk : M.sub K J)
    (hl : ∀ j, M.mem j L ↔ M.mem j J ∧ ¬ M.mem j K)
    (hd : M.Map δ U K) (sur : M.Onto δ U K) (ind : Induced M H K L F)
    (ord : Ordered M C d I a T P) (hx : Quotient M C I G X)
    (hy : Quotient M C J H Y) (hq : Quotient M C L F Q)
    (π : M.Map k T X) (proj : ∀ x, M.mem x T → M.mem x (M.app k x))
    (hf : M.Map f X Y) (m : M.mem q Q)
    (mode : Large M T P (fun x => Normal M I J U δ L x (M.app f (M.app k x)) q))
    (distinct : Large M T P (fun x => ∀ y, M.mem y (M.app f (M.app k x)) → M.InjOn y J)) :
    Diagram M I J G H U K L δ := by
  have both := ZF.large_and ord.2.1 mode distinct
  have each (g) (hg : M.mem g G) :
      (∀ i, M.mem i I → (M.mem i U ↔ M.mem (M.app g i) U)) ∧
      ∃ h, M.mem h H ∧ (∀ j, M.mem j L → M.app h j = j) ∧
        ∀ i, M.mem i U → M.app δ (M.app g i) = M.app h (M.app δ i) := by
    obtain ⟨x,y,mx,my,⟨u,dis⟩,⟨v,_⟩,e⟩ :=
      ordered_shift z hc dd ml (z.kfinite hi) ag hg ord both
    have eq := same_class z (z.kfinite hi) ag hx (π.2 _ mx).1 (π.2 _ my).1
      (proj x mx) (proj y my) hg e
    rw [← eq] at v
    exact normal_compare z (z.kfinite hj) hu hk hl hd ag ah ind hy
      (hf.2 _ (π.2 _ mx).1).1 dis hq m hg e u v
  exact ⟨hu,hk,hl,hd,sur,fun g h => (each g h).1,fun g h => (each g h).2⟩

/-- The actual ordered projection pushes the ordered ultrafilter to the original
quotient law on *all* internal events. -/
theorem ordered_image (hi : finite M I) (ag : action M C I a G)
    (ord : Ordered M C d I a T P) (hx : law M C d I a G X W)
    (π : M.Map k T X) (proj : ∀ x, M.mem x T → M.mem x (M.app k x)) :
    Image M T P X k W := by
  intro A
  have test (s : M.sub A X) : M.mem A W ↔ Large M T P (fun t => M.mem (M.app k t) A) := by
    obtain ⟨B,n,e⟩ := z.preimage π A
    refine ((ZF.law_iff.mp hx).2.2 _ s).trans
      (Iff.trans ?_ (((ord.2.2 _ n).symm).trans (z.large_iff ord.2.1 n _ e)))
    constructor
    · intro h
      apply ZF.ae_mono h
      rintro u _ ⟨o,m,x,v,w⟩
      have xt := orbit_tuple hx.1 (s _ m) v
      have a' := (ord.1 x).mpr xt
      have eq := z.ext _ _ fun y => (centered z (z.kfinite hi) ag hx.1 (π.2 _ a').1
        (proj x a') y).trans (centered z (z.kfinite hi) ag hx.1 (s _ m) v y).symm
      exact ⟨x,(e _ a').mpr (eq.symm ▸ m),xt,w⟩
    · intro h
      apply ZF.ae_mono h
      rintro u _ ⟨x,m,_,w⟩
      exact ⟨_,(e _ (n _ m)).mp m,x,proj _ (n _ m),w⟩
  exact ⟨fun m => ⟨z.powerset_uf hx.2.1 m,(test (z.powerset_uf hx.2.1 m)).mp m⟩,
    fun h => (test h.1).mpr h.2⟩
end IU874.PermJoin
