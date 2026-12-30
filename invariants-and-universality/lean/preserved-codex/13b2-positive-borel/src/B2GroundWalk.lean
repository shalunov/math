import B2GroundMove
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}

structure coneWalk (M : Presentation O) (p Y b f : V.obj) : Prop where
  rows : V.Map f V.omega M.carrier
  start : V.app f V.empty = p
  desc : ∀ i, V.mem i V.omega → IU11121.Forcing.Refines O (V.app f (V.succ i)) (V.app f i)
  meets : ∀ D, V.mem D Y → ∃ i, V.mem i V.omega ∧ V.mem (V.app f i) D
  pins : ∀ i, V.mem i V.omega → ∃ u, fixesPrefix M b (V.app f (V.succ i)) i u

theorem coneList.walk [Countable V.obj] (l : coneList M p Y) (v : O.valid p)
    (c : Count V Y) (b : V.obj) : ∃ f, coneWalk M p Y b f := by
  obtain ⟨I,m,h⟩ := c
  obtain ⟨A,e⟩ := onCone.make M p
  obtain ⟨K,k⟩ := V.cartesian V.omega A
  obtain ⟨u,s₁,z⟩ := nextRowAt.make b l m h e k
  have zero := V.laws.infinity.1.1
  have init := (product_entry k _ _).mpr ⟨zero,(e p).mpr ⟨v,v,O.refl _ v⟩⟩
  obtain ⟨g,gm,r⟩ := V.iterate s₁ init
  have next (n a) (hn : V.mem n V.omega) (eq : V.app g n = V.ordered n a) :
      ∃ q, V.app g (V.succ n) = V.ordered (V.succ n) q ∧
        IU11121.Forcing.Refines O q a ∧
        (∀ D, V.mem D Y → V.atPair I D n → V.mem q D) ∧
        ∃ x, fixesPrefix M b q n x := by
    obtain ⟨i,j,x,y,u₀,v₀,w₀,c₀,d,t⟩ := z _ (gm.2 _ hn).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (eq.symm.trans u₀)
    obtain rfl := rightAfter.iff.mp w₀
    exact ⟨y,(V.run_eval s₁ gm r _ hn).trans v₀,(M.edge _ _).mp c₀,d,t⟩
  have rows : ∀ n, V.mem n V.omega → ∃ a o, V.atPair g n o ∧ o = V.ordered n a := by
    refine V.induct (V.env g)
      (fun s => ∃ a o, V.atPair (s 1) (s 0) o ∧ o = V.ordered (s 0) a)
      (by int16410) ⟨p,_,r.1,rfl⟩ ?_
    rintro n t ⟨a,o,u₀,v₀⟩
    obtain ⟨q,w₀,_⟩ := next _ _ t ((map_at gm u₀).trans v₀)
    exact ⟨q,_,(gm.2 _ (V.laws.infinity.1.2 _ t)).2,w₀⟩
  obtain ⟨R,d⟩ := V.relate V.omega M.carrier (V.env g)
    (fun s => ∃ o, V.atPair (s 2) (s 0) o ∧ o = V.ordered (s 0) (s 1)) (by int16410)
  change V.Rel V.omega M.carrier R (fun n a => ∃ o, V.atPair g n o ∧ o = V.ordered n a) at d
  obtain ⟨f,fm,j⟩ := select d (fun n t => by
    obtain ⟨a,o,w,rfl⟩ := rows n t
    have ha := ((product_entry k _ _).mp (pair_domain gm w).2).2
    exact ⟨a,(M.valid _).mpr ((e _).mp ha).1,_,w,rfl⟩)
  have proj (n) (t : V.mem n V.omega) : V.app g n = V.ordered n (V.app f n) := by
    obtain ⟨_,u₀,v₀⟩ := j n t
    exact (map_at gm u₀).trans v₀
  have step (n) (t : V.mem n V.omega) :
      IU11121.Forcing.Refines O (V.app f (V.succ n)) (V.app f n) ∧
        (∀ D, V.mem D Y → V.atPair I D n → V.mem (V.app f (V.succ n)) D) ∧
        ∃ x, fixesPrefix M b (V.app f (V.succ n)) n x := by
    obtain ⟨q,w,c₀⟩ := next _ _ t (proj n t)
    rw [(ordered_inj (M := V) ((proj _ (V.laws.infinity.1.2 _ t)).symm.trans w)).2]
    exact c₀
  refine ⟨f,fm,(ordered_inj (M := V) ((proj _ zero).symm.trans (map_at gm r.1))).2,
    fun i t => (step i t).1,?_,fun i t => (step i t).2.2⟩
  intro D a
  obtain ⟨i₀,t⟩ := m.2 _ a
  exact ⟨_,V.laws.infinity.1.2 _ i₀,(step _ i₀).2.1 D a t⟩

end IU13B2.Dyadic.InternalTree.Loom
