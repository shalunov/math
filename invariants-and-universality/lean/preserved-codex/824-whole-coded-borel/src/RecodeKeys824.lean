import ConePlayTable824
import WinBitAction824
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

open Syntax Indexed

def addresses (W H K : M.obj) :=
  Game.words M.toSets H ∧ M.Map K H M.omega ∧
  ∀ t, M.mem t H → ∃ j : O M.toSets, M.app K t = j.val ∧ Game.key h W t j

include h in
theorem addresses_exist (w : Approx.works M.toSets W) : ∃ H K, addresses h W H K := by
  obtain ⟨H,u⟩ := Game.finite_domain h
  let a := push W (push M.omega (push M.one fun _ => M.two))
  let P := fun t y => ∃ j : O M.toSets, y = j.val ∧ Game.key h W t j
  have form : ∀ t, M.mem t H → ∀ y b, (Game.keyF 3 2 0 4 5 6).holds M.mem
      (push y (push b (push t a))) ↔ P t y :=
    fun t _ y b => Game.key_ok h (push y (push b (push t a))) 3 2 0 4 5 6 rfl rfl rfl
  have total : ∀ t, M.mem t H → ∃ y, M.mem y M.omega ∧ P t y ∧ ∀ z, P t z → z = y := by
    intro t g
    obtain ⟨j,d⟩ := Game.key_total h w u t g
    refine ⟨_,j.property,⟨j,rfl,d⟩,?_⟩
    rintro z ⟨i,rfl,e⟩
    rw [Game.key_single h e d]
  obtain ⟨K,m,p⟩ := h.tabulate P _ a form total
  exact ⟨H,K,u,m,p⟩

def query (H K : M.obj) (x : Real M) (i j : N M) :=
  ∃ t, M.mem t H ∧ wordLength (M:=M) t i ∧ Agree x (streamReal M t) i ∧ M.atPair K t j.v

theorem queryD {j : Γ → N M} (H K : M.obj) (x : RV A a) (n : Num A i) (k : Num A j) :
    D A (fun t => query H K (a t) (i t) (j t)) := by
  apply D.ex
  let v := V.last A
  exact (v.mem (V.const H)).and ((wordLengthD v n.up).and
    ((agreeD x.up (streamRealD v) n.up).and ((v.ord k.up.v).mem (V.const K))))

theorem positionD (side : Bool) (n : Num A i) :
    Num A (fun t => playerIndex side (i t)) := by
  cases side
  · exact (n.add n).s
  · exact n.add n

variable {x : Real M} {n j : N M}

theorem query_total (d : addresses h W H K) (x : Real M) (i : N M) :
    ∃ j, query H K x i j := by
  obtain ⟨t,m,p⟩ := Game.initial h (bit_graph_real h x) ⟨_,i.ok⟩
  have v := (d.1 t).mpr ⟨⟨_,i.ok⟩,m⟩
  have b := d.2.1.2 t v
  exact ⟨⟨_,b.1⟩,t,v,(length_map_iff h (n:=i) m i).mpr rfl,(agrees_word h x m).mpr p,b.2⟩

theorem query_read (d : addresses h W H K) (dt : Game.describes h W r T)
    (t : Game.turns M.toSets E) (o : Game.obeys M.toSets E T (binary x) side)
    {y : Real M} (ag : Agree x y (playerIndex side n))
    (q : query H K y (playerIndex side n) j) :
    M.app r j.v = (bit x (playerIndex side n)).v := by
  obtain ⟨u,e,l,b,g⟩ := q
  obtain ⟨m,mu⟩ := (d.1 u).mp e
  let i : N M := ⟨_,m.property⟩
  have eq := (length_map_iff h (n:=i) mu _).mp l
  have ma : M.Map u (playerIndex side n).v M.two := eq ▸ (show M.Map u i.v M.two from mu)
  obtain ⟨k,z,v⟩ := d.2.2 _ e
  have g' := (h.fmap d.2.1 g).2
  have c := (agrees_word h x (n:=playerIndex side n) ma).mp
    (fun p v' => (ag p v').trans (b p v'))
  rw [← g',z,← dt u k v,o _ (alternating_owner t side n) _ ma c]
  exact bit_graph_read h x _

end Brief824.Degree.ConeMachine
