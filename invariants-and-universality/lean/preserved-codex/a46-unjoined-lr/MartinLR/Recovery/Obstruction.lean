import MartinLR.Recovery.WrongRow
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

def Obstruction (E : Real M) (β C : Real M → Real M) (i : N M) (U : Real M)
    (l j e w : N M) (x f z h r s : Real M) :=
  r ≠ z ∧ Strip l r ∧ Kept U j s ∧
  ∀ p, ∃ d, Later fun n =>
    Charges (data C i) s r z d n p ∧
    ∃ k m L, Correct z k (Triangle.table m L) ∧ High f e (lo (lo i)) n w (hi i) k m L ∧
      TruePrice E β C (strong (data C i)) x z h i n w k m L ∧
      Nearby E β C i U l j w x r s n k m L

theorem obstruction (v : UniformPrice C i U z j l)
    (a : Evidence E β C τ μ i x z h f e w D)
    (b : Feasible E β C i U l j w D x f (join r s)) (t : r ≠ z) :
    Obstruction E β C i U l j e w x f z h r s := by
  have ⟨g,y⟩ : Strip l r ∧ Kept U j s := by simpa only [Domain,even_join,odd_join] using b.1
  refine ⟨t,g,y,fun p => ?_⟩
  obtain ⟨d,u⟩ := v r g t p
  refine ⟨d,(u s y).map ?_⟩
  intro n c
  obtain ⟨k,m,L,h₁,h₂⟩ := high_table a.1 n
  let q := cp k (cp m L)
  have e : OpenAt D (cp n q) (join x f) := by
    apply (a.2.2.2.1 _ _).mpr
    simpa only [q,HighCut,lo_cp,hi_cp] using h₂
  refine ⟨c.1,k,m,L,h₁,h₂,?_,?_⟩
  · simpa only [q,lo_cp,hi_cp] using a.2.2.2.2.2 _ _ e
  simpa only [q,lo_cp,hi_cp] using nearby b e

def Alternative (E : Real M) (β C τ μ : Real M → Real M) (i : N M)
    (o : AddressOrder M) (Φ : Real M → M.obj) (U x : Real M) :=
  ∃ z h l j, MarkAt (Blocks LexLE o.Lex) x (join z h) ∧ Strip l z ∧ Kept U j h ∧
    ∀ f, Φ x = degree f → ∃ e w D, Evidence E β C τ μ i x z h f e w D ∧
      EffectivelyClosed (join x f) (Feasible E β C i U l j w D x f) ∧
      Feasible E β C i U l j w D x f (join z h) ∧
      (TLe (IU8114.jump x) f ∨ ∃ r s, Feasible E β C i U l j w D x f (join r s) ∧
        Obstruction E β C i U l j e w x f z h r s)

theorem alternative (a : Observations E β C τ μ i o Φ U x)
    (c : Check (bit x) (Avoids (Candidates E β C i U))) (d : Raises Φ x) :
    Alternative E β C τ μ i o Φ U x := by
  obtain ⟨z,h,l,j,t,p,q,b,g,v⟩ := a
  refine ⟨z,h,l,j,t,p,q,fun f y => ?_⟩
  obtain ⟨e,w,D,m⟩ := v f y
  obtain ⟨r,r₀,r₁,_⟩ := d
  have u : TLe x f := r₁.trans ((degree_eq _ _).mp (r₀.symm.trans y)).1
  refine ⟨e,w,D,m,feasible_closed c m.2.2.1 b w,feasible_true m p q,
    or_iff_not_imp_left.mpr (fun n => ?_)⟩
  obtain ⟨r,s,h,t⟩ := if_no_jump t u m p q c b n
  exact ⟨r,s,t,obstruction g m t h⟩

end MartinLR.Recovery.Hidden
