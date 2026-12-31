import MartinLR.Recovery.Feasible
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open FirstJump Signed
open FirstJump.Coding.Internal (Clock vd Later)
variable {Φ : Real M → M.obj} {E : Real M} {H : Real M → Prop} {o : AddressOrder M}
variable {g β C τ μ : Real M → Real M}

open Triangle RR.Internal.Cubical
variable {D f h B : Real M} {e l p : N M}

theorem if_no_jump (a : MarkAt (Blocks LexLE o.Lex) x (join z h)) (u : TLe x f)
    (v : Evidence E β C τ μ i x z h f e w D) (b : Strip l z) (q : Kept U j h)
    (d : Check (bit x) (Avoids (Candidates E β C i U)))
    (t : EffectivelyClosed x (Domain U l j))
    (g : ¬TLe (IU8114.jump x) f) :
    ∃ r s, r ≠ z ∧ Feasible E β C i U l j w D x f (join r s) := by
  obtain ⟨m,P,p,mem,u₀⟩ := a
  apply Classical.byContradiction
  intro c
  have l : ∀ r s, P (join r s) → LexLE z r :=
    fun _ _ a => (blocks_iff.mp (u₀ _ a)).1
  have h := feasible_closed d v.2.2.1 t w
  apply g
  apply TLe.trans _ (join_le u (TLe.refl _))
  apply recover_first p mem m l (join_l x f) h (feasible_true v b q)
  exact fun r s t => not_not.mp (fun e => c ⟨r,s,e,t⟩)

def Nearby (E : Real M) (β C : Real M → Real M) (i : N M) (U : Real M)
    (l j w : N M) (x r s : Real M) (n k m L : N M) :=
  ∀ q, ∃ x' r' s', Agree x x' q ∧ Agree r r' q ∧ Agree s s' q ∧
    Strip l r' ∧ Kept U j s' ∧ TruePrice E β C (strong (data C i)) x' r' s' i n w k m L

theorem nearby (b : Feasible E β C i U l j w D x f (join r s)) {q : N M}
    (a : OpenAt D (cp n q) (join x f)) :
    Nearby E β C i U l j w x r s n (lo q) (lo (hi q)) (hi (hi q)) := by
  intro d
  obtain ⟨x',y',h,v,g⟩ := b.2 _ a (ev d)
  obtain ⟨r',s',rfl⟩ := join_surj y'
  obtain ⟨p,u⟩ := split_inter v
  refine ⟨x',r',s',h.mono (leP ..),p,u,?_⟩
  simpa only [Candidates,lo_cp,hi_cp,even_join,odd_join] using g

end MartinLR.Recovery.Hidden
