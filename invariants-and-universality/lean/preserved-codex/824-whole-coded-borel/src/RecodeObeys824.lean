import RecodePlacement824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {Γ : Type u} {A : Ctx M Γ} {a : Γ → Real M} {i : Γ → N M} {s : Γ → M.obj}
variable {H K W E T r f : M.obj} {side : Bool}

variable {x b : Real M}
theorem owner_iff (t : Game.turns M.toSets E) (side : Bool) (i : Indexed.O M.toSets) :
    Game.owner M.toSets E side i ↔ ∃ n : N M, i.val = (playerIndex side n).v := by
  let j : N M := ⟨_,i.property⟩
  constructor
  · intro v
    obtain ⟨n,l|l⟩ := index_cases side j
    · exact ⟨n,congrArg N.v l⟩
    have e : i = ⟨_,(playerIndex (!side) n).ok⟩ := Subtype.ext (congrArg N.v l)
    rw [e] at v
    have a := v.symm.trans (alternating_owner t (!side) n)
    cases side <;> simp at a
  · rintro ⟨n,e⟩
    rw [show i = ⟨_,(playerIndex side n).ok⟩ from Subtype.ext e]
    exact alternating_owner t side n

include h
theorem played_one (m : M.Map T H M.two) (u : Game.words M.toSets H)
    (c : ∀ i, bit x i = 1 ↔ saysOne H T side b x i)
    (n : N M) (s : M.obj) (ms : M.Map s (playerIndex side n).v M.two)
    (a : Word.begins M.toSets (binary (mergePlay side x b)) (playerIndex side n).v s) :
    M.app T s = M.app (binary (mergePlay side x b)) (playerIndex side n).v := by
  let i := playerIndex side n
  have w := (u s).mpr ⟨⟨_,i.ok⟩,ms⟩
  have v := (agrees_word h _ (n:=i) ms).mpr a
  apply h.bit_present (m.2 _ w).1 ((bit_graph_real h _).2 _ i.ok).1
  change (M.app T s = M.one) ↔ (M.app (graphOf (bit (mergePlay side x b))) i.v = M.one)
  rw [bit_graph_read h _ i,show i = playerIndex side n from rfl,merge_own]
  have z : (bit x n).v = M.one ↔ bit x n = 1 := ⟨fun t => N.ext t,fun t => congrArg N.v t⟩
  rw [z,c]
  constructor
  · exact fun f => ⟨s,w,(length_map_iff h (n:=i) ms _).mpr rfl,v,(h.cell_app m w _).mpr f⟩
  · rintro ⟨t,o,l,g,q⟩
    obtain ⟨k,r⟩ := (u t).mp o
    let j : N M := ⟨_,k.property⟩
    have e : j = i := (length_map_iff h (n:=j) r _).mp l
    have mt : M.Map t i.v M.two := e ▸ (show M.Map t j.v M.two from r)
    have gt := (agrees_word h _ (n:=i) mt).mp g
    have st : s = t := h.graph_ext ms mt (fun z d => (a z d).symm.trans (gt z d))
    rw [st]
    exact (h.fmap m q).2

theorem merge_obeys (t : Game.turns M.toSets E) (g : Game.strategy M.toSets T)
    (side : Bool) (b : Real M) :
    ∃ x : Real M, Game.obeys M.toSets E T (binary (mergePlay side x b)) side := by
  obtain ⟨H,u,m⟩ := g
  obtain ⟨x,c⟩ := full_placement H T side b
  refine ⟨x,?_⟩
  intro i o
  obtain ⟨n,e⟩ := (owner_iff t side i).mp o
  rw [e]
  exact played_one h m u c n

end Brief824.Degree.ConeMachine
