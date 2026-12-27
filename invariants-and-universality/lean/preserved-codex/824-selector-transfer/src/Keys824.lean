import FinitePlays824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

def key (W t : M.obj) (i : O M) :=
  ∃ n k : O M, M.Map t n.val M.two ∧ hist M W t n.val k.val ∧ i = slot h n k

theorem nonzero (n k : O M) : slot h n k ≠ zero h := by
  intro b
  let j := pair h n k
  have g : idx M M.one j.val M.empty := by
    have a := Indexed.index h (one h) j
    change idx M M.one j.val (slot h n k).val at a
    rw [b] at a
    exact a
  obtain ⟨_,_,_,S,⟨_,_,_,sur⟩,s⟩ := g
  obtain ⟨m,u⟩ := Address.max_witness h (one h).property j.property
  have z : M.mem M.empty M.one := h.zero_le h.zero_nat
  have l : M.mem M.empty m := by
    rcases u with ⟨rfl,_⟩|⟨rfl,v⟩
    · exact z
    · exact Address.lt_trans h j.property z v
  have a := (s (M.ordered M.empty M.empty)).mpr ⟨_,_,M.empty,m,h.zero_nat,h.zero_nat,rfl,
    .inl ⟨rfl,.inl rfl⟩,u,.inl l⟩
  obtain ⟨i,e,_⟩ := sur _ a
  exact h.empty_spec i e

variable {W t t' : M.obj} {i j : O M}
theorem key_single (a : key h W t i) (b : key h W t j) : i = j := by
  obtain ⟨n,k,g,z,rfl⟩ := a
  obtain ⟨m,l,u,q,rfl⟩ := b
  obtain rfl := length_unique h (n := n) (m := m) g u
  obtain rfl := hist_unique h (n := n) (k := k) (l := l) z q
  rfl

theorem key_injective (a : key h W t i) (b : key h W t' i) : t = t' := by
  obtain ⟨n,k,g,z,rfl⟩ := a
  obtain ⟨m,l,u,q,e⟩ := b
  obtain ⟨rfl,rfl⟩ := (pair_eq h).mp ((pair_eq h).mp e).2
  apply h.graph_ext g u
  intro a v
  exact h.bit_present (g.2 _ v).1 (u.2 _ v).1 ((z.1 a v).symm.trans (q.1 a v))

theorem key_total (w : works M W) {H : M.obj} (u : words M H) (t : M.obj) (e : M.mem t H) :
    ∃ i, key h W t i := by
  obtain ⟨n,v⟩ := (u _).mp e
  obtain ⟨k,b⟩ := word_history h (n := n) w v
  exact ⟨_,n,k,v,b,rfl⟩
end Brief824.Game
