import B2OwnAgreeTest
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {S₀ : returnData V} {U' g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)



include q₀ in
theorem ownedQuotient.replaceRow (i : ownedIndex V A S₀ a D)
    (e : ownedIndex V A S₀ b C) (r : V.mem u A) (v : fiberChange V S₀.f a b D C u)
    (x : V.mem g₀ X) (m : V.Map g₀ C X) :
    ∃ g, V.mem g X ∧ V.Map g D X ∧ fiberValue V p g a = fiberValue V p g₀ b ∧
      ∀ x, V.mem x D → V.app g x = V.app g₀ (V.app u x) := by
  have l : requestFormula V (fun _ f g _ _ t z => ∃ y, V.atPair f t y ∧ V.atPair g y z) :=
    ⟨by int16410,fun _ _ _ _ _ _ => relativeTicket.output _ _ (relativeTicket.atPair _ _ _ _)⟩
  obtain ⟨g,gx,n,h⟩ := q₀.path.obtainRow q₀.lists q₀.low q₀.domain q₀.level i.dom l
    (q₀.sub _ r) x x x (fun _ t =>
      ⟨_,(m.2 _ (v.1.2 _ t).1).1,_,(v.1.2 _ t).2,(m.2 _ (v.1.2 _ t).1).2⟩)
  have b : ∀ x, V.mem x D → V.app g x = V.app g₀ (V.app u x) := by
    intro t o
    obtain ⟨_,a,b⟩ := h _ o
    rw [map_at v.1 a,map_at m b]
  exact ⟨_,gx,n,q₀.reindex i e r v gx x n m b,b⟩

include q₀ in
theorem ownedQuotient.singleBack (i : ownedIndex V A S₀ a D) (j' : ownedIndex V A S₀ b C)
    (x₀ : V.mem g₀ X) (x₁ : V.mem g₁ X) (x₂ : V.mem g₂ X)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X) (s : V.Map g₂ C X)
    (eq : ∀ y, V.mem y D → V.app g₁ y = V.pair (V.app g₀ y) (V.app g₀ y))
    (hit : V.mem (fiberValue V p g₂ b) (fiberValue V p g₁ a)) :
    fiberValue V p g₂ b = fiberValue V p g₀ a := by
  obtain ⟨_,_,_,_,t,r,z,w,y⟩ := q₀.joint i j'
  obtain ⟨_,ax,ma,ea,ra⟩ := q₀.replaceRow t i r w x₀ m
  obtain ⟨_,bx,mb,eb,rb⟩ := q₀.replaceRow t i r w x₁ n
  obtain ⟨_,cx,mc,ec,_⟩ := q₀.replaceRow t j' z y x₂ s
  rw [← ec,← eb] at hit
  rw [← ec,← ea]
  obtain ⟨R,d,h,o⟩ := (q₀.memHit t cx bx mc mb).mp hit
  refine (q₀.eqHit t cx ax mc ma).mpr ⟨_,d,h,fun x l => (o _ l).trans ?_⟩
  dsimp only
  rw [rb _ l,eq _ (w.1.2 _ l).1,ra _ l,V.laws.pair_spec]
  exact ⟨fun k => k.elim id id,Or.inl⟩

include q₀ in
theorem ownedQuotient.fork (i : ownedIndex V A S₀ a D) (j' : ownedIndex V A S₀ b C)
    (x₀ : V.mem g₀ X) (x₁ : V.mem g₁ X) (x₂ : V.mem g₂ X) (x₃ : V.mem h₀ X)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X) (s : V.Map g₂ D X) (r : V.Map h₀ C X)
    (eq : ∀ y, V.mem y D → V.app g₂ y = V.pair (V.app g₀ y) (V.app g₁ y))
    (hit : V.mem (fiberValue V p h₀ b) (fiberValue V p g₂ a)) :
    fiberValue V p h₀ b = fiberValue V p g₀ a ∨ fiberValue V p h₀ b = fiberValue V p g₁ a := by
  obtain ⟨g,gx,t,h⟩ := q₀.singleton i x₀ m
  obtain ⟨f,fx,t',h'⟩ := q₀.singleton i x₁ n
  obtain ⟨R,u,z,p'⟩ := q₀.event j' i x₃ x₂ r s
  obtain ⟨U,v,z',q⟩ := q₀.event j' i x₃ gx r t
  obtain ⟨W,w,z'',q'⟩ := q₀.event j' i x₃ fx r t'
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) → ∀ y, V.mem y (s 1) →
      V.atPair (s 2) x y → V.atPair (s 3) x y ∨ V.atPair (s 4) x y) := by
    repeat' first | apply relativeTicket.inside | apply relativeTicket.either |
      apply relativeTicket.imp | apply relativeTicket.atPair
  have cut := q₀.inner.read rule (push C (push D (push R (push U (V.env W))))) (by
    rintro (_|_|_|_|l); exact j'.dom; exact i.dom; exact u; exact v; exact w)
  have e := cut.mp (by
    intro x xC y yD
    change V.atPair R x y → V.atPair U x y ∨ V.atPair W x y
    rw [p' _ _ xC yD,q _ _ xC yD,q' _ _ xC yD,eq _ yD,h _ yD,h' _ yD,
      V.laws.pair_spec,V.laws.pair_spec,V.laws.pair_spec]
    exact fun l => l.imp (fun a => .inl a) (fun a => .inl a))
    _ j'.hit _ i.hit (z.mp hit)
  exact e.imp (fun l => q₀.singleBack i j' x₀ gx x₃ m t r h (z'.mpr l))
    (fun l => q₀.singleBack i j' x₁ fx x₃ n t' r h' (z''.mpr l))


end IU13B2.Dyadic.InternalTree.Loom
