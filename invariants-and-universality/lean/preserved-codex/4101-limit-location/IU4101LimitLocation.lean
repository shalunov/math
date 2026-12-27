import IU4101ParentedBorel

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift
open IU4102.Native Classical
noncomputable section
namespace IU4101LimitLocation
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 24000000
set_option maxRecDepth 11000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def PrefixKey (d y : M.obj) := ∃ i x, M.mem i d ∧ y = M.ordered i x

theorem prefix_key_code {d y : Γ → M.obj} (dd : V A d) (dy : V A y) :
    IU823FO.D A (fun s => PrefixKey (d s) (y s)) := by
  apply IU823FO.D.ex
  apply IU823FO.D.ex
  let i := (V.last A).up
  let x := V.last A.up
  exact (i.mem dd.up.up).and (dy.up.up.eq (i.ord x))

def word (p : M.obj) (n : N M) :=
  IU311Internal.cut M p (PrefixKey (S n).v)

theorem word_code {p : Γ → M.obj} {n : Γ → N M} (dp : V A p) (dn : Num A n) :
    V A (fun s => word (p s) (n s)) :=
  IU311Internal.vCut dp (prefix_key_code dn.s.v.up (V.last A))

theorem word_past (p : M.obj) (n : N M) : IU4103.past p (S n).v (word p n) := by
  intro x
  change M.mem x (word p n) ↔ M.mem x p ∧ ∃ k, M.mem k (S n).v ∧ IU4103.grade x k
  rw [word,IU311Internal.mem_cut _ (prefix_key_code (V.const (S n).v) (V.root M))]
  exact and_congr Iff.rfl
    ⟨fun ⟨i,y,h,e⟩ => ⟨i,h,y,(pair_iff _ _ _).mpr e⟩,
      fun ⟨i,h,y,e⟩ => ⟨i,y,h,(pair_iff _ _ _).mp e⟩⟩

theorem word_exact (H : IU4102.ZF M.obj) {p t : M.obj} {n : N M}
    (h : PhysicalPrefix M.omega p n.v t) : word p n = t := by
  obtain ⟨d,_,nd,w⟩ := h
  have own : IU4102.succ n.v (S n).v := by
    intro x
    change M.mem x (M.succ n.v) ↔ _
    change M.mem x (M.sUnion (M.pair n.v (M.pair n.v n.v))) ↔ M.mem x n.v ∨ x = n.v
    rw [M.union_spec]
    constructor
    · rintro ⟨b,hb,hx⟩
      rcases (M.pair_spec _ _ _).mp hb with rfl|rfl
      · exact .inl hx
      · exact .inr (((M.pair_spec _ _ _).mp hx).elim id id)
    · rintro (h|rfl)
      · exact ⟨n.v,(M.pair_spec _ _ _).mpr (.inl rfl),h⟩
      · exact ⟨M.pair n.v n.v,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩
  have e : d = (S n).v := M.ext _ _ fun x => (nd x).trans (own x).symm
  subst d
  exact IU4103.pastUnique H (word_past p n) w

def rung (L u : M.obj) (n : N M) :=
  read M (read M L u) n.v

def wordBank (W r : M.obj) :=
  pick M.empty (fun b => M.atPair W r b)

theorem word_bank_code (W : M.obj) {r : Γ → M.obj} (dr : V A r) :
    V A (fun s => wordBank W (r s)) :=
  V.pick (V.const M.empty) ((dr.up.ord (V.last A)).mem (V.const W))

theorem word_bank_read {a L W r b : M.obj} (words : PhysicalWordBijections M.omega a L W)
    (rb : IU4102.val W r b) : wordBank W r = b :=
  pick_spec ((val_iff _ _ _).mp rb) (fun x h => words.distinct r x b ((val_iff _ _ _).mpr h) rb)

def address (L W u p : M.obj) (n : N M) :=
  read M (wordBank W (rung L u n)) (word p n)

def rawPath (u D : M.obj) (k : N M) :=
  read M (read M D u) k.v

theorem rung_code (L u : M.obj) {n : Γ → N M} (dn : Num A n) :
    V A (fun s => rung L u (n s)) :=
  ((V.const L).rd (V.const u)).rd dn.v

theorem address_code (L W u : M.obj) {p : Γ → M.obj} {n : Γ → N M}
    (dp : V A p) (dn : Num A n) :
    Num A (fun s => asN M (address L W u (p s) (n s))) :=
  Num.norm ((word_bank_code W (rung_code L u dn)).rd (word_code dp dn))

theorem raw_path_code (u : M.obj) {D : Γ → M.obj} {k : Γ → N M}
    (dD : V A D) (dk : Num A k) :
    V A (fun s => rawPath u (D s) (k s)) :=
  (dD.rd (V.const u)).rd dk.v

theorem rung_read {a L u r : M.obj} (lad : IU4102.ladder M.omega a L)
    {n : N M} (nr : IU4102.rel L u n.v r) : rung L u n = r := by
  obtain ⟨f,uf,nr⟩ := nr
  unfold rung
  rw [read_old lad.1 uf]
  rcases lad.2 u f uf with h|h
  · exact read_old h.1 nr
  · exact read_old h.1 nr

theorem actual_location_read (P : RawPlan M) {L W u p r k : M.obj}
    (lad : IU4102.ladder M.omega P.a L) (words : PhysicalWordBijections M.omega P.a L W)
    (ua : M.mem u P.a)
    {n : N M} (h : PhysicalLocation M.omega L W u p n.v r k) :
    rung L u n = r ∧ address L W u p n = k ∧ M.mem k M.omega := by
  obtain ⟨t,b,nr,pt,wb,bk⟩ := h
  have wt := word_exact P.H pt
  obtain ⟨d,_,nd,_⟩ := pt
  obtain ⟨e,we,g,_,_⟩ := words.slots u n.v r d ua nr nd
  have ee := words.distinct r e b we wb
  subst e
  have rw' := rung_read lad nr
  refine ⟨rw',?_,(IU4103.typed g bk).2⟩
  unfold address
  rw [rw',wt,word_bank_read words wb]
  exact read_old g bk

end IU4101LimitLocation
