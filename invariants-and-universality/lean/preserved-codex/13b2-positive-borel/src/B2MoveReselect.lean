import B2MoveGood
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open IU16410.ZFCModel.Bank13B2
variable {J : V.obj → Prop} {i l r U L H F D : V.obj}

theorem groundGood.reselect (h : groundGood V B J)
    (p : markedPacket M α X Y β f B T u τ ρ ξ)
    (bound : ∀ i, J i → V.mem k i → V.mem α i ∧ V.mem β i) (g : Generic O S) :
    goodAt (extension M g) (sharpMarkedGenericImage M g B) (checkedTail M g J k)
      (packetValue M g T) := by
  rintro _ ⟨i,j,q,rfl⟩ n s t a b r w m φ
  obtain ⟨s',l,e⟩ := a.old
  obtain ⟨t',d,c⟩ := b.old
  obtain ⟨u₀,v₀⟩ := bound _ j q
  apply p.lift (h.permutation j u₀ v₀ l d) g r w _ φ
  intro z
  rcases m z with ⟨eq,fix|early⟩|⟨x,xr,xw⟩
  · rw [← eq]
    exact fix.move _
  · obtain ⟨y,o,old⟩ := ((extension_spec M g).1 _ _).mp early
    have yord := ord_mem (h.ord _ j) o
    exact .inl ⟨y,y,yord,yord,.inl ⟨rfl,.inr o⟩,old,old.trans eq⟩
  exact .inl ⟨s' x,t' x,h.ord _ (l.1 x).1,h.ord _ (d.1 x).1,.inr ⟨x,rfl,rfl⟩,
    (e x).trans xr,(c x).trans xw⟩

theorem goodAt.inside {I P : V.obj → Prop} (h : goodAt V I J P)
    (pa : P a) (d : Formula) : goodAt V (insidePredicate V.mem I a d) J P := by
  intro i z n s t r w u v m φ
  have e := h i z n s t r w (push a u) (push a v)
    (by intro l; cases l with | zero => exact .inl ⟨rfl,.inl pa⟩ | succ j => exact m j)
    (sharpRelativize d 0 (sharpRename Nat.succ φ))
  rw [restrictInside,restrictInside] at e
  exact (sharp_class_rename V.mem (insidePredicate V.mem I a d) φ Nat.succ (push a u)).symm.trans
    (e.trans (sharp_class_rename V.mem (insidePredicate V.mem I a d) φ Nat.succ (push a v)))

end IU13B2.Dyadic.InternalTree.Loom
