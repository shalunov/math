import TreeRoster
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

open StemCode
variable {π : V.obj}

structure Code (W : Stock V) (A U f π b d B R r : V.obj) : Prop where
  stored : FixLabels.Stored W π b d r B R
  real : V.mem r A
  graph : V.mem R A
  tape : V.mem r (V.app f (C V))
  range : V.mem R U
  real_eq : V.app f r = r
  rows_eq : V.app f R = R
  grid : V.app f π = π
  book : Book V (V.app f W.Q) (V.app f π) (V.app f b)
  entry : V.atPair (V.app f d) r R
  decode : V.app (V.app f d) r = R

theorem store (h : Ready W H A U f N forms) (old : OldCodes W π b A)
    (k : Book V W.Q π b) (e : Decoder V W.Q π b d)
    (k₀ : V.mem π A) (k₁ : V.mem b A) (e₀ : V.mem d A) (r₀ : Result W A U f F B) :
    ∃ R r, Code W A U f π b d B R r := by
  obtain ⟨R,r,o,j,l,t,y⟩ := old B r₀.old r₀.carrier r₀.count
  have z := recover_roster k e r₀.carrier l t y
  obtain ⟨_,_,m⟩ := e.1
  have p := (m.2 _ t).2
  rw [z] at p
  have i : FixLabels.Stored W π b d r B R :=
    ⟨t,r₀.carrier,r₀.count,l,y,p,z⟩
  have w := h.data.candidate
  have c := w.slice.d
  have eq := c.rows (W := W) l r₀.carrier o
  have u := c.real t j
  have q := c.decoded e i e₀ j o
  exact ⟨_,_,i,j,o,w.slice.reals.mpr ⟨u ▸ (c.maps.1.2 _ j).1,t⟩,eq ▸ (c.maps.1.2 _ o).1,
    u,eq,c.grid k.1 k₀,w.book h.app k k₁ k₀,q.1,q.2⟩

structure OneStep (W : Stock V) (H A U f N π b d p F g R v : V.obj) (forms : List Formula) : Prop where
  stage : Stage W H A U f N p F g R v forms
  reals : Unchanged V U f v
  rosters : ∀ n, V.mem n U →
    Maximal V (V.app f W.Q) (V.app v (V.app f N)) (V.app v n) →
    ∃ L r, Code W A U f π b d (V.app v n) L r
  master : ∀ q, Triple W (V.ordered p q) →
    Refines (tripleOrder W) (V.ordered (V.sUnion F) q) (V.ordered p q) ∧
    Direct W A (V.ordered (V.sUnion F) q)

end IU13B2.Dyadic.InternalTree
