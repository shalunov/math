import RiseGraft
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax

def Screen (V : ZFCModel.{0}) (P E b U : V.obj) :=
  (∀ t, V.mem t U → V.atPair E t b) ∧ anti V P E U ∧
  ∀ s, V.atPair E s b → ∃ t, V.mem t U ∧ Bank13B2.common V P E s t

variable (M : Presentation O)
theorem selected (h : Generic O G) (hb : b ∈ G) (j : Screen V M.carrier M.edges b U) :
    ∃ t ∈ G, V.mem t U := by
  obtain ⟨D,m⟩ := V.cut M.carrier (push U (V.env M.edges))
    (fun s => ∃ t, V.mem t (s 1) ∧ V.atPair (s 2) (s 0) t) (by int16410)
  obtain ⟨p,i,d|d⟩ := h.ground D
  · obtain ⟨_,t,k,e⟩ := (m _).mp d
    exact ⟨_,h.weaker _ i _ ((M.edge _ _).mp e),k⟩
  obtain ⟨s,_,u,v⟩ := h.directed _ i _ hb
  obtain ⟨t,k,r,l,y,z⟩ := j.2.2 _ ((M.edge _ _).mpr v)
  exact (d r (((M.edge _ _).mp y).trans u) ((m _).mpr ⟨l,t,k,z⟩)).elim

theorem single_choice (h : Generic O G) (j : Screen V M.carrier M.edges b U)
    (r : t ∈ G) (s : p ∈ G) (u : V.mem t U) (l : V.mem p U) : t = p := by
  obtain ⟨q,m,i,k⟩ := h.directed _ r _ s
  exact j.2.1 _ _ u l ⟨_,(M.valid _).mpr (h.valid _ m),(M.edge _ _).mpr i,(M.edge _ _).mpr k⟩

def Stitch (V : ZFCModel.{0}) (E U F x p : V.obj) :=
  ∃ t v, V.mem t U ∧ V.atPair F t v ∧ V.atPair E p t ∧ Belongs V E p x v

def Patch (V : ZFCModel.{0}) (E U F K y w : V.obj) :=
  ∀ x p, V.atPair w x p ↔ V.mem x (children V (V.sUnion (children V y))) ∧
    V.mem p K ∧ Stitch V E U F x p

theorem stitch_small (m : Universe V k χ H) (u : V.mem K H) (s : V.mem y H)
    (E U F : V.obj) : ∃ w, V.mem w H ∧ Patch V E U F K y w := by
  obtain ⟨w,d⟩ := V.relate (children V (V.sUnion (children V y))) K (push E (push U (V.env F)))
    (fun s => Stitch V (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold Stitch; repeat first | apply D.atom | apply D.atPair | apply dBelongs | apply D.both | apply D.some)
  change V.Rel (children V (V.sUnion (children V y))) K w (Stitch V E U F) at d
  obtain ⟨B,t⟩ := V.cartesian (children V (V.sUnion (children V y))) K
  have h : V.mem (children V (V.sUnion (children V y))) H :=
    small_union m (small_union m (small_union m (small_union m (small_union m s))))
  refine ⟨w,m.subset (small_product m h u t) (fun _ l => (t _).mpr (d.1 _ l)),?_⟩
  intro x p
  constructor
  · intro l
    obtain ⟨_,_,i,j,e⟩ := d.1 _ l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨i,j,(d.2 _ _ i j).mp l⟩
  exact fun ⟨i,j,l⟩ => (d.2 _ _ i j).mpr l

end IU13B2.Dyadic.InternalTree.Rise
