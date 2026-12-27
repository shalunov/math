import MatchResidual

/-!
Enumeration for a partial algebra with a distinguished element and operations
indexed by internal naturals. A leaf has code zero or a tagged initial index.
A node stores the operation index and the pair of child codes. Separation and
leastness replace external recursion on the length of a program.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000

variable {S A B o r s n x : V}

private def UNode (A B o r n x : V) :=
  (n = M.zero ∧ x = o) ∨
  ∃ k, n = M.succ k ∧ ((∃ i, M.Enc h.pairTable M.zero i k ∧ M.App A i x) ∨
    ∃ t u i j g a, M.Enc h.pairTable (M.succ t) u k ∧ M.Enc h.pairTable i j u ∧
      M.App r i g ∧ M.App r j a ∧ M.App B (M.op t (M.op g a)) x)

private def UClosed (S A B o r : V) :=
  ∀ n x, M.E n M.N → M.E x S → h.UNode A B o r n x → M.App r n x

private theorem unode_map (inc : ∀ i f, M.App r i f → M.App s i f)
    (e : h.UNode A B o r n x) : h.UNode A B o s n x := by
  rcases e with v|⟨k,e,v|⟨t,u,i,j,g,a,d,p,ig,ja,b⟩⟩
  · exact .inl v
  · exact .inr ⟨k,e,.inl v⟩
  · exact .inr ⟨k,e,.inr ⟨t,u,i,j,g,a,d,p,inc _ _ ig,inc _ _ ja,b⟩⟩

private theorem unode_unique {y : V}
    (detA : ∀ i x y, M.App A i x → M.App A i y → x = y)
    (detB : ∀ t g a x y, M.App B (M.op t (M.op g a)) x → M.App B (M.op t (M.op g a)) y → x = y)
    (det : ∀ i x y, M.App s i x → M.App r i y → x = y)
    (u : h.UNode A B o s n x) (v : h.UNode A B o r n y) : x = y := by
  rcases u with ⟨rfl,rfl⟩|⟨k,rfl,u⟩ <;> rcases v with ⟨e,rfl⟩|⟨l,e,v⟩
  · rfl
  · exact (h.succ_ne_zero e.symm).elim
  · exact (h.succ_ne_zero e).elim
  · obtain rfl := h.succ_cancel e
    rcases u with ⟨i,d,a⟩|⟨t,p,i,j,g,a,d,e,ig,ja,b⟩ <;>
      rcases v with ⟨i',d',a'⟩|⟨t',p',i',j',g',a',d',e',ig',ja',b'⟩
    · obtain rfl := (h.enc_inj d d').2
      exact detA _ _ _ a a'
    · exact (h.succ_ne_zero (h.enc_inj d' d).1).elim
    · exact (h.succ_ne_zero (h.enc_inj d d').1).elim
    · obtain ⟨eq,rfl⟩ := h.enc_inj d d'
      obtain rfl := h.succ_cancel eq
      obtain ⟨rfl,rfl⟩ := h.enc_inj e e'
      obtain rfl := det _ _ _ ig ig'
      obtain rfl := det _ _ _ ja ja'
      exact detB _ _ _ _ _ b b'

include h in
theorem use_tree (ho : M.E o S)
    (detA : ∀ i x y, M.App A i x → M.App A i y → x = y)
    (detB : ∀ t g a x y, M.App B (M.op t (M.op g a)) x → M.App B (M.op t (M.op g a)) y → x = y) :
    ∃ r, (∀ n x, M.App r n x → M.E n M.N ∧ M.E x S) ∧
      (∀ n x y, M.App r n x → M.App r n y → x = y) ∧ M.App r M.zero o ∧
      (∀ i x, M.E i M.N → M.E x S → M.App A i x → ∃ n, M.App r n x) ∧
      (∀ i j g a t x, M.App r i g → M.App r j a → M.E t M.N → M.E x S →
        M.App B (M.op t (M.op g a)) x → ∃ n, M.App r n x) ∧
      ∀ W, M.E o W → (∀ i x, M.E i M.N → M.E x S → M.App A i x → M.E x W) →
        (∀ t g a x, M.E t M.N → M.E g W → M.E a W → M.E x S →
          M.App B (M.op t (M.op g a)) x → M.E x W) → ∀ n x, M.App r n x → M.E x W := by
  let p := fun n x => ∀ s, h.UClosed S A B o s → M.App s n x
  obtain ⟨r,_,er⟩ := h.graph M.N S p (by unfold p UClosed UNode Enc; zf_form)
  have typed (n x) (e : M.App r n x) : M.E n M.N ∧ M.E x S :=
    ⟨((er _ _).mp e).1,((er _ _).mp e).2.1⟩
  have least (s) (cs : h.UClosed S A B o s) (n x) (e : M.App r n x) : M.App s n x :=
    ((er _ _).mp e).2.2 s cs
  have cr : h.UClosed S A B o r := fun n x hn hx u =>
    (er _ _).mpr ⟨hn,hx,fun s cs => cs n x hn hx (h.unode_map (least s cs) u)⟩
  obtain ⟨q,_,eq⟩ := h.graph M.N S (h.UNode A B o r) (by unfold UNode Enc; zf_form)
  have qr (i g) (e : M.App q i g) : M.App r i g := by
    obtain ⟨hi,hg,u⟩ := (eq _ _).mp e
    exact cr _ _ hi hg u
  have cq : h.UClosed S A B o q :=
    fun _ _ hn hx u => (eq _ _).mpr ⟨hn,hx,h.unode_map qr u⟩
  have inv (n x) (e : M.App r n x) := ((eq _ _).mp (least _ cq n x e)).2.2
  obtain ⟨s,_,es⟩ := h.graph M.N S
    (fun n x => M.App r n x ∧ ∀ y, M.App r n y → x = y) (by zf_form)
  have det (n x y) (u : M.App s n x) := ((es _ _).mp u).2.2.2 y
  have cs : h.UClosed S A B o s := by
    intro n x hn hx node
    have rs := h.unode_map (s := r) (fun _ _ e => ((es _ _).mp e).2.2.1) node
    exact (es _ _).mpr ⟨hn,hx,cr _ _ hn hx rs,
      fun _ v => h.unode_unique detA detB det node (inv _ _ v)⟩
  refine ⟨r,typed,fun n x y e => det n x y (least s cs _ _ e),
    cr _ _ h.ind.1 ho (.inl ⟨rfl,rfl⟩),?_,?_,?_⟩
  · intro i x hi hx ix
    obtain ⟨k,hk,ek,_⟩ := h.pair_table_total h.ind.1 hi
    exact ⟨_,cr _ _ (h.ind.2 _ hk) hx (.inr ⟨k,rfl,.inl ⟨i,ek,ix⟩⟩)⟩
  · intro i j g a t x ig ja ht hx b
    obtain ⟨u,hu,eu,_⟩ := h.pair_table_total (typed _ _ ig).1 (typed _ _ ja).1
    obtain ⟨k,hk,ek,_⟩ := h.pair_table_total (h.ind.2 _ ht) hu
    exact ⟨_,cr _ _ (h.ind.2 _ hk) hx (.inr ⟨k,rfl,.inr ⟨t,u,i,j,g,a,ek,eu,ig,ja,b⟩⟩)⟩

  · intro W wo leaf branch
    obtain ⟨d,_,ed⟩ := h.graph M.N S (fun _ x => M.E x W) (by zf_form)
    have get {i x} (a : M.App d i x) := ((ed _ _).mp a).2.2
    have cd : h.UClosed S A B o d := by
      intro n x hn hx hit
      refine (ed _ _).mpr ⟨hn,hx,?_⟩
      rcases hit with ⟨_,rfl⟩|⟨k,_,⟨i,eq,ix⟩|⟨t,u,i,j,g,a,eq,_,ig,ja,b⟩⟩
      · exact wo
      · exact leaf i x ((h.pairTable_spec _ _ _).mp eq).2.1 hx ix
      · exact branch t g a x ((h.nat_props ((h.pairTable_spec _ _ _).mp eq).1).1 _ h.ord_next) (get ig) (get ja) hx b
    exact fun n x rx => get (least _ cd n x rx)

end IU872.ZF.Ops.Model
