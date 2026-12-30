import B2ShortReading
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

def shortPair (V : ZFCModel.{0}) (B γ n z t w w' : V.obj) :=
  ∀ p, V.mem p V.omega →
    (∃ x, (V.mem x (V.succ (V.succ γ)) ∨ x = V.adjoin B γ) ∧
      V.app w p = V.ordered (V.succ V.empty) x ∧ V.app w' p = V.ordered (V.succ V.empty) x) ∨
    ∃ k, V.mem k n ∧ V.app w p = V.ordered V.empty (V.app z k) ∧
      V.app w' p = V.ordered V.empty (V.app t k)

theorem wordAlong.move (a₁ : wordAlong V B γ X H w a)
    (v : V.mem p V.omega) (e : V.app w p = V.ordered V.empty x) :
    V.app a p = V.app H x := by
  rcases a₁ _ v with ⟨_,_,u,_⟩|⟨_,_,u,o⟩
  · have ht := (ordered_inj (u.symm.trans e)).1
    exact (V.laws.empty_spec V.empty (show V.mem V.empty V.empty from by have v := (V.mem_succ V.empty V.empty).mpr (.inr rfl); rw [ht] at v; exact v)).elim
  rw [o,(ordered_inj (u.symm.trans e)).2]

theorem wordAlong.constant (a₁ : wordAlong V B γ X H w a)
    (v : V.mem p V.omega) (e : V.app w p = V.ordered (V.succ V.empty) x) :
    V.app a p = x := by
  rcases a₁ _ v with ⟨_,_,u,o⟩|⟨_,_,u,_⟩
  · exact o.trans (ordered_inj (u.symm.trans e)).2
  have ht := (ordered_inj (e.symm.trans u)).1
  exact (V.laws.empty_spec V.empty (show V.mem V.empty V.empty from by have v := (V.mem_succ V.empty V.empty).mpr (.inr rfl); rw [ht] at v; exact v)).elim

theorem shortPair.decode (m : shortPair V B γ n z t₀ w w')
    (r : shortReading V B γ X H j U L K E D Q)
    (s : shortReading V B γ Y H' j' U' L' K E' D' Q')
    (f : V.Map w V.omega W) (g : V.Map w' V.omega W')
    (x : risingTuple V n X z) (y : risingTuple V n Y t₀)
    (o : V.Ordinal i) (d : V.mem (V.succ γ) i) :
    ∃ a b, V.mem a E ∧ V.mem b E' ∧ supportAssignment V (V.adjoin B γ) i n z t₀ H H' a b ∧
      ∀ c, V.mem c K → (V.atPair Q c w ↔ V.atPair D c a) ∧ (V.atPair Q' c w' ↔ V.atPair D' c b) := by
  obtain ⟨a,v,h,u⟩ := r.decode (w := w) (by
    intro p l
    rcases m p l with ⟨x,q,e,_⟩|⟨k,b,e,_⟩
    · exact .inl ⟨x,q,e⟩
    exact .inr ⟨_,(x.1.2 _ b).1,e⟩) f
  obtain ⟨b,v',h',u'⟩ := s.decode (w := w') (by
    intro p l
    rcases m p l with ⟨x,q,_,e⟩|⟨k,b,_,e⟩
    · exact .inl ⟨x,q,e⟩
    exact .inr ⟨_,(y.1.2 _ b).1,e⟩) g
  refine ⟨a,b,v,v',?_,fun c t => ⟨u c t,u' c t⟩⟩
  intro p l
  rcases m p l with ⟨x,q,e,z⟩|⟨k,b,e,z⟩
  · have c := h.constant l e
    refine .inl ⟨c.trans (h'.constant l z).symm,?_⟩
    rw [c]
    rcases q with a|a
    · exact .inr (((V.mem_succ _ _).mp a).elim (o.1 _ d _) (fun e => e.symm ▸ d))
    exact .inl a
  exact .inr ⟨k,b,(h.move l e).symm,(h'.move l z).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
