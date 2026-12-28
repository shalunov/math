import IU13BDerivedRows

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

open IU13B1.Reflection
/-- A local system at a fixed height. The same embedding supplies all
the rows and agrees with the predicate through the prescribed level. -/
def System (M : ZFCModel.{0}) (δ A κ l H N j R : M.obj) :=
  levels M (M.succ δ) H ∧ Domain M (M.app H (M.succ δ)) N j κ ∧
    M.mem l (M.app j κ) ∧ M.sub (M.app H l) N ∧
    (∀ x, M.mem x (M.app H l) → (M.mem x A ↔ M.mem x (M.app j A))) ∧
    Rows M κ j R ∧ Ultra M κ (M.app R κ) ∧ Normal M κ (M.app R κ) ∧
    ∀ z, M.mem z (M.app j κ) → ∀ d f, M.mem d κ → M.Map f d (M.power κ) →
      ∃ Y, M.mem Y (M.app R z) ∧ ∀ i, M.mem i d → ∀ a, M.mem a Y →
        (M.mem a (M.app f i) ↔ M.mem z (M.app j (M.app f i)))

def Abundant (M : ZFCModel.{0}) (δ : M.obj) :=
  ∀ V A C b, levels M δ V → M.sub A (M.app V δ) → clubAt M δ C → M.mem b δ →
    ∃ κ, M.mem κ δ ∧ M.mem b κ ∧ M.mem κ C ∧ Inaccessible M κ ∧
      StrongBelow M δ A κ ∧ ∀ l, M.mem κ l → M.mem l δ →
        ∃ H N j R, System M δ A κ l H N j R

theorem abundant (w : Woodin M δ) : Abundant M δ := by
  intro V A C b v p c u
  obtain ⟨κ,k,card,o,hb,hc,s⟩ := w.on_club v p c u
  refine ⟨κ,k,hb,hc,s.critical w.1 v card o k,s,?_⟩
  intro l j₀ l₀
  obtain ⟨H,N,j,m,n,e,_,a,fix,move,sub,pres⟩ :=
    s l j₀ l₀ (M.succ δ) (next_ordinal w.1.1.1) (at_top _ _)
  have d := domain w.1 k card m n e fix
  obtain ⟨R,t⟩ := rows d
  have mk := e.map_trans n a card.1.1 _ move _ j₀
  exact ⟨H,N,j,R,m,d,move,sub,pres,t,(t.2 _ mk).2.1 (not_self M _),(t.2 _ mk).2.2 rfl,
    fun z hz _ _ => along d (t.2 _ hz).1 hz⟩

theorem internal (w : Woodin M δ) (c : M.mem b δ) :
    ∃ κ U, M.mem b κ ∧ M.mem κ δ ∧ Inaccessible M κ ∧ Ultra M κ U ∧ Normal M κ U ∧
      Homogeneous M κ U := by
  obtain ⟨V,v,_⟩ := w.2
  have ic : M.InfiniteCard δ := ⟨w.1.1,.inr w.1.2.1⟩
  have cl : clubAt M δ δ := ⟨fun _ h => h,fun _ h => larger ic h,fun _ h _ => h⟩
  obtain ⟨κ,i,u,_,k,_,s⟩ := abundant w V δ δ b v (v.ordinals w.1.1.1 (at_top _ _)) cl c
  obtain ⟨l,a,t⟩ := larger ic i
  obtain ⟨_,_,_,R,_,_,_,_,_,_,m,n,_⟩ := s l t a
  exact ⟨κ,M.app R κ,u,i,k,m,n,m.homogeneous⟩

end IU13B1.Derived
