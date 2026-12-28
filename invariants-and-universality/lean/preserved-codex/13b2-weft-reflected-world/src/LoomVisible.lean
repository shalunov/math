import LoomHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

/-- The union of stems can be read on the active triples themselves. -/
theorem exposes (z₀ : Generic (tripleOrder W) G)
    (i₀ : Inclusion (Ext (factor_first z₀)) E)
    (l : ∀ u, i₀.j (ck (factor_first z₀) u) = e.j u) {r : E.obj}
    (w : FromStems i₀ (secondFilter z₀) r) (v : E.obj) :
    E.mem v r ↔ ∃ p s H, V.ordered p (V.ordered s H) ∈ G ∧ E.mem v (e.j s) := by
  rw [w]
  let j := emb (factor_first z₀)
  constructor
  · rintro ⟨s,H,⟨p,a,y,q⟩,k⟩
    obtain ⟨b,c,o,rfl⟩ := split_stock W (triple_simple.mp (z₀.valid _ y)).2.1
    change j.j (V.ordered b c) = _ at q
    rw [j.ordered] at q
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := Ext (factor_first z₀)) q
    exact ⟨p,b,c,y,by rw [←l]; exact k⟩
  rintro ⟨p,s,H,b,c⟩
  exact ⟨j.j s,j.j H,⟨_,_,b,j.ordered _ _⟩,by rw [←l] at c; exact c⟩

def MarkStem (V : ZFCModel.{0}) (k x n : V.obj) :=
  ∃ p s H v, x = V.ordered p (V.ordered s H) ∧ V.mem v s ∧ V.atPair k v n

theorem mark_step (h : Refines (tripleOrder W) x y) (m : MarkStem V k y n) :
    MarkStem V k x n := by
  obtain ⟨p,s,H,_,_,_,rfl⟩ := split_triple W h.1
  obtain ⟨q,t,K,v,rfl,d,a⟩ := m
  exact ⟨_,_,_,_,rfl,((step_iff _ _ _ _ _ _ _).mp h.2.2).2.1 _ d,a⟩

theorem mark_transfer (e : Inclusion V E) (x k n : V.obj) (w : Triple W x) :
    MarkStem E (e.j k) (e.j x) (e.j n) ↔ MarkStem V k x n := by
  obtain ⟨p,s,H,_,_,_,rfl⟩ := split_triple W w
  rw [e.ordered,e.ordered]
  constructor
  · rintro ⟨_,_,_,v,y,b,c⟩
    obtain ⟨rfl,t⟩ := ordered_inj (M := E) y
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) t
    obtain ⟨_,l,rfl⟩ := (e.members _ _).mp b
    exact ⟨_,_,_,_,rfl,l,(e.graph _ _ _).mp c⟩
  rintro ⟨_,_,_,_,y,b,c⟩
  obtain ⟨rfl,t⟩ := ordered_inj (M := V) y
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
  exact ⟨_,_,_,_,rfl,(e.mem _ _).mpr b,(e.graph _ _ _).mpr c⟩

end IU13B2.Dyadic.InternalTree.Loom
