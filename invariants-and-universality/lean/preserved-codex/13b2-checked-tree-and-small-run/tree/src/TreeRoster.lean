import TreeNoReals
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

def RowRule (V : ZFCModel.{0}) (o z B R : V.obj) :=
  (B = z ∧ R = z) ∨ V.Map R o B ∧ ∀ x, V.mem x B → ∃ i, V.mem i o ∧ V.atPair R i x

theorem row_rule :
    RowRule V V.omega V.empty B R ↔ StemCode.Roster V B R := by
  unfold RowRule StemCode.Roster
  apply or_congr Iff.rfl
  apply and_congr_right
  intro l
  constructor
  · intro h x e
    obtain ⟨_,i,y⟩ := h _ e
    exact ⟨_,i,map_at l y⟩
  intro h x e
  obtain ⟨_,i,rfl⟩ := h _ e
  exact ⟨_,i,(l.2 _ i).2⟩

def Writes (V : ZFCModel.{0}) (o z π b R r : V.obj) :=
  ∀ i k, V.mem i o → V.mem k o →
    (Bit V π r i k ↔ Paint V z b R i k)

def OldCodes (W : Stock V) (π b : V.obj) (A : V.obj) :=
  ∀ B, V.mem B A → V.sub B W.Q → Count V B → ∃ R r, V.mem R A ∧ V.mem r A ∧
    StemCode.Roster V B R ∧ V.mem r (C V) ∧ Written V π b R r

variable {π : V.obj}

theorem old_codes (h : Universe V k χ H) (q : V.mem W.Q H) (o : V.mem V.omega H)
    (c : V.mem (C V) H) (j : Book V W.Q π b) : Enough V H (OldCodes W π b) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (push V.omega (V.env V.empty))
    (fun s => ∃ B, s 0 = V.ordered B B ∧ RowRule V (s 2) (s 3) B (s 1)) (by
      unfold RowRule
      repeat first | apply D.graph | apply D.some | apply D.orderedEq | apply D.both | apply D.atom
                   | apply D.atPair | apply D.every | apply D.imp | apply D.either | apply D.equal)
  obtain ⟨_,u⟩ := V.relate T H (push V.omega (push V.empty (push π (push b (V.env (C V))))))
    (fun s => ∃ R, s 0 = V.ordered R R ∧ V.mem (s 1) (s 6) ∧
      Writes V (s 2) (s 3) (s 4) (s 5) R (s 1)) (by
        unfold Writes Bit Address
        repeat first | apply dPaint | apply D.some | apply D.orderedEq | apply D.both | apply D.atom
                     | apply D.atPair | apply D.every | apply D.iff | apply D.imp)
  apply ((collect t r).both (collect t u)).apply
  rintro A _ ⟨m,n⟩ D y s w
  obtain ⟨R,l⟩ := roster_exists w
  have e : V.mem R H := by
    rcases l with ⟨_,rfl⟩|⟨a,_⟩
    · exact h.transitive _ o _ V.laws.infinity.1.1
    exact small_map h o a (fun _ g => h.transitive _ q _ (s _ (a.2 _ g).1))
  obtain ⟨R',v,_,g,p⟩ := m _ _ y y ⟨_,e,D,rfl,row_rule.mpr l⟩
  obtain rfl := (ordered_inj (M := V) g).1
  obtain ⟨_,d,z⟩ := write_real j.1 b R'
  obtain ⟨_,i,_,a,f,u⟩ := n _ _ v v ⟨_,h.transitive _ c _ d,R',rfl,d,z⟩
  obtain rfl := (ordered_inj (M := V) a).1
  exact ⟨_,_,v,i,row_rule.mp p,f,u⟩

end IU13B2.Dyadic.InternalTree
