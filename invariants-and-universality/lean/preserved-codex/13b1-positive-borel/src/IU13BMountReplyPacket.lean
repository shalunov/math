import IU13BMountWitnessPreserve
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

def Keyed (N : ZFCModel.{0}) (z a : N.obj) (P : N.obj → Prop) :=
  ∃ x, z = N.ordered a x ∧ P x

theorem keyed_code (p a : Nat) {Q : (N : ZFCModel.{0}) → N.obj → (Nat → N.obj) → Prop}
    (code : Scope.codesIn Q) :
    Scope.codesIn (fun N U r => Keyed N (r p) (r a) (fun x => Q N U (push x r))) := by
  refine ciChange (ciSome (ciAnd (ciOrdered (p+1) (a+1) 0) code)) ?_
  intro N U tr r h
  constructor
  · rintro ⟨x,_,eq,q⟩
    exact ⟨x,eq,q⟩
  rintro ⟨x,eq,q⟩
  exact ⟨x,(ordered_parts tr (show N.mem (N.ordered (r a) x) U from eq ▸ h p)).2,eq,q⟩

theorem keyed_iff {P : M.obj → Prop} :
    Keyed M y a P ↔ ∃ x, y = M.ordered a x ∧ P x := Iff.rfl

def PacketAt (N : ZFCModel.{0}) (z n l k t u w b s : N.obj) :=
  z = N.ordered n (N.ordered l (N.ordered k (N.ordered t
    (N.ordered u (N.ordered w (N.ordered b s))))))

theorem packet_code (z n l k t u w b s : Nat) :
    Scope.codesIn (fun N _ r => PacketAt N (r z) (r n) (r l) (r k) (r t) (r u) (r w) (r b) (r s)) := by
  refine changeCode (keyed_code z n (keyed_code 0 (l+1) (keyed_code 0 (k+2)
    (keyed_code 0 (t+3) (keyed_code 0 (u+4) (keyed_code 0 (w+5)
      (ciOrdered 0 (b+6) (s+6)))))))) ?_
  intro N U v
  change (∃ a₁, v z = N.ordered (v n) a₁ ∧ ∃ a₂, a₁ = N.ordered (v l) a₂ ∧
    ∃ a₃, a₂ = N.ordered (v k) a₃ ∧ ∃ a₄, a₃ = N.ordered (v t) a₄ ∧
    ∃ a₅, a₄ = N.ordered (v u) a₅ ∧ ∃ a₆, a₅ = N.ordered (v w) a₆ ∧
    a₆ = N.ordered (v b) (v s)) ↔ _
  constructor
  · rintro ⟨_,e,_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,rfl⟩
    exact e
  intro e
  exact ⟨_,e,_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,rfl⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
