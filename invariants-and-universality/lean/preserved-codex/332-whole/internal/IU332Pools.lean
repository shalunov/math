import IU332Size
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

def tag (n k : N M) := M.singleton (cp n k).v
def chain (n i : N M) := cut M (Cantor M) fun w =>
  ∃ k : N M, i ≤ k ∧ w = tag n k

theorem tag_real (n k : N M) : M.mem (tag n k) (Cantor M) :=
  (M.power_spec _ _).mpr fun _ h => ((singleton_iff _ _).mp h).symm ▸ (cp n k).ok
theorem tag_inj {n m k j : N M} (h : tag n k = tag m j) : n = m ∧ k = j := by
  have u : M.mem (cp n k).v (tag n k) := (singleton_iff _ _).mpr rfl
  rw [h] at u
  exact cp_inj (N.ext ((singleton_iff _ _).mp u))

variable {Γ : Type u} {A : Ctx M Γ} {a : Γ → M.obj} {b c : Γ → N M}
theorem vTag (hb : Num A b) (hc : Num A c) : V A fun x => tag (b x) (c x) := by
  unfold tag Sets.singleton; adfo
theorem vChain (hb : Num A b) (hc : Num A c) : V A fun x => chain (b x) (c x) := by
  unfold chain
  repeat' first | with_reducible apply vTag | adstep

theorem mem_chain (n i : N M) (w : M.obj) :
    M.mem w (chain n i) ↔ ∃ k : N M, i ≤ k ∧ w = tag n k := by
  unfold chain
  rw [mem_cut _ (by repeat' first | with_reducible apply vTag | adstep)]
  exact ⟨And.right,fun h => ⟨by obtain ⟨_,_,rfl⟩ := h; exact tag_real _ _,h⟩⟩

theorem contains (n i : N M) : M.mem (tag n i) (chain n i) :=
  (mem_chain _ _ _).mpr ⟨_,refl _,rfl⟩

theorem chain_X (n i : N M) : X M (chain n i) := by
  obtain ⟨g,og,eg⟩ := map_exists M.omega
    (f:=fun j => tag n (if i ≤ asN M j then asN M j else i)) (by
      apply vTag <;> adfo)
  obtain ⟨q,oq,eq⟩ := map_exists M.omega
    (f:=fun j => tag n (plus i (asN M j))) (by apply vTag <;> adfo)
  refine ⟨⟨g,⟨og,fun j hj => ?_⟩,fun w => ?_⟩,q,oq,?_,?_⟩
  · rw [eg j hj,letter_iff]
    exact .inl (tag_real _ _)
  · rw [mem_chain]
    constructor
    · rintro ⟨k,ik,rfl⟩
      exact ⟨tag_real _ _,k,by rw [eg _ k.ok,asN_v,ite_eq_left ik]⟩
    · rintro ⟨_,k,rfl⟩
      rw [eg _ k.ok,asN_v]
      split
      · rename_i p; exact ⟨k,p,rfl⟩
      · exact ⟨_,refl _,rfl⟩
  · intro x y hx hy e
    rw [eq x hx,eq y hy] at e
    have inj := cancel (tag_inj e).2
    have d : (⟨x,hx⟩ : N M) = ⟨y,hy⟩ := by
      rw [← asN_v (⟨x,hx⟩ : N M),← asN_v (⟨y,hy⟩ : N M)]
      exact inj
    exact congrArg N.v d
  · intro j hj
    rw [eq _ hj]
    exact (mem_chain _ _ _).mpr ⟨_,leP _ _,rfl⟩

variable {i j n m : N M}
theorem chain_sub : M.sub (chain n i) (chain m j) ↔ n = m ∧ j ≤ i := by
  constructor
  · intro h
    obtain ⟨k,l,e⟩ := (mem_chain _ _ _).mp (h _ (contains n i))
    obtain ⟨a,b⟩ := tag_inj e
    exact ⟨a,b.symm ▸ l⟩
  · rintro ⟨rfl,l⟩ w hw
    obtain ⟨k,ik,rfl⟩ := (mem_chain _ _ _).mp hw
    exact (mem_chain _ _ _).mpr ⟨_,ll l ik,rfl⟩

theorem chain_inj (h : chain n i = chain m j) : n = m ∧ i = j := by
  have k := chain_sub.mp (show M.sub (chain n i) (chain m j) by rw [h]; exact fun _ u => u)
  have l := chain_sub.mp (show M.sub (chain m j) (chain n i) by rw [h]; exact fun _ u => u)
  exact ⟨k.1,anti l.2 k.2⟩

theorem pool_disjoint (d : n ≠ m) (w : M.obj) (h : M.mem w (chain n i)) :
    ¬ M.mem w (chain m j) := by
  intro k
  obtain ⟨_,_,rfl⟩ := (mem_chain _ _ _).mp h
  obtain ⟨_,_,e⟩ := (mem_chain _ _ _).mp k
  exact d (tag_inj e).1

theorem comparable : Comp M (chain n i) (chain m j) ↔ n = m ∧ i ≠ j := by
  constructor
  · rintro ⟨ne,p⟩
    have same := p.elim (fun h => (chain_sub.mp h).1) fun h => (chain_sub.mp h).1.symm
    subst m
    exact ⟨rfl,fun e => ne (e ▸ rfl)⟩
  · rintro ⟨rfl,d⟩
    refine ⟨fun e => d (chain_inj e).2,?_⟩
    rcases total j i with k|k
    · exact .inl (chain_sub.mpr ⟨rfl,k⟩)
    · exact .inr (chain_sub.mpr ⟨rfl,.inr k⟩)

def width (r : M.obj) (n : N M) :=
  if M.mem n.v r then S (S (S (ev n))) else S (S (ev n))
theorem width_pos (r : M.obj) (n : N M) : (0 : N M) < width r n := by
  unfold width
  split <;> exact ltS.mpr (zle _)
theorem width_eq (r : M.obj) : width r m = S (S (S (ev n))) ↔ m = n ∧ M.mem n.v r := by
  have even (a b : N M) (e : ev a = ev b ∨ ev a = S (ev b)) : a = b := by
    rcases total a b with h|h
    · rcases h with h|h
      · exact h
      · have lt := evlt h
        rcases e with e|e
        · rw [e] at lt; exact (nlt (le_of_lt (next _)) lt).elim
        · rw [e] at lt; exact (nlt (le_of_lt (trans (next _) (next _))) lt).elim
    · have lt := evlt h
      rcases e with e|e
      · rw [e] at lt; exact (nlt (le_of_lt (next _)) lt).elim
      · rw [e] at lt; exact (ir _ lt).elim
  constructor
  · intro h
    unfold width at h
    split at h
    · rename_i x
      have e := even m n (.inl (injS (injS (injS h))))
      exact ⟨e,e ▸ x⟩
    · have e := even m n (.inr (injS (injS h)))
      subst m
      exact (ne_of_lt (next _) (injS (injS h))).elim
  · rintro ⟨rfl,p⟩
    exact ite_eq_left p

end IU332AD
