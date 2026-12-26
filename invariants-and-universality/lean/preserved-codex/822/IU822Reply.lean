import IU822Boundary
import IU822Baire

/-! Select the shortest successful reply and then the least move of that length.
Decisions at a successful input persist throughout the corresponding cylinder.
The strategy is total on internal histories, with zero used if no reply exists. -/
namespace IU822Internal
open FirstOrder FirstOrder.Language Code DiagProb StrategyCoding JoinProof OpenRead
universe u
variable {M : Type u} [L.Structure M]

def replyLength (s p v r n : M) : Prop :=
  ∃ a, reply s p v a r n

def leastReply (s p v a r n : M) : Prop :=
  (reply s p v a r n) ∧ ((∀ m, (mem m n) → (¬ (replyLength s p v r m))) ∧ (∀ b, (mem b a) → (¬ (reply s p v b r n))))

def replyAt (s p v r a : M) : Prop :=
  (∃ n, leastReply s p v a r n) ∨ ((¬ (admitsReply s p v r)) ∧ (zero a))

def pick (s r w p a : M) : Prop :=
  ∃ i k v, (history p i) ∧ ((position i k) ∧ ((app w k v) ∧ (replyAt s p v r a)))

def pickPair (s r w p q : M) : Prop :=
  ∃ a, (orderedPair q p a) ∧ (pick s r w p a)

namespace Code

theorem dreplyLength {α : Type} (s p v r n : α) :
    Expressible (M := M) (fun valuation => replyLength (valuation s) (valuation p) (valuation v) (valuation r) (valuation n)) :=
  dex (dreply (.inl s) (.inl p) (.inl v) (.inr ()) (.inl r) (.inl n))

theorem dleastReply {α : Type} (s p v a r n : α) :
    Expressible (M := M) (fun valuation => leastReply (valuation s) (valuation p) (valuation v) (valuation a) (valuation r) (valuation n)) :=
  dand (dreply s p v a r n) (dand (dall (dimp (dmem (.inr ()) (.inl n)) (dnot (dreplyLength (.inl s) (.inl p) (.inl v) (.inl r) (.inr ()))))) (dall (dimp (dmem (.inr ()) (.inl a)) (dnot (dreply (.inl s) (.inl p) (.inl v) (.inr ()) (.inl r) (.inl n))))))

theorem dreplyAt {α : Type} (s p v r a : α) :
    Expressible (M := M) (fun valuation => replyAt (valuation s) (valuation p) (valuation v) (valuation r) (valuation a)) :=
  dor (dex (dleastReply (.inl s) (.inl p) (.inl v) (.inl a) (.inl r) (.inr ()))) (dand (dnot (dadmitsReply s p v r)) (dzero a))

theorem dpick {α : Type} (s r w p a : α) :
    Expressible (M := M) (fun valuation => pick (valuation s) (valuation r) (valuation w) (valuation p) (valuation a)) :=
  dex (dex (dex (dand (dhistory (.inl (.inl (.inl p))) (.inl (.inl (.inr ())))) (dand (dposition (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl w))) (.inl (.inr ())) (.inr ())) (dreplyAt (.inl (.inl (.inl s))) (.inl (.inl (.inl p))) (.inr ()) (.inl (.inl (.inl r))) (.inl (.inl (.inl a)))))))))

theorem dpickPair {α : Type} (s r w p q : α) :
    Expressible (M := M) (fun valuation => pickPair (valuation s) (valuation r) (valuation w) (valuation p) (valuation q)) :=
  dex (dand (dorderedPair (.inl q) (.inl p) (.inr ())) (dpick (.inl s) (.inl r) (.inl w) (.inl p) (.inr ())))

end Code

theorem reply.move_nat {s p v a r n : M} (hr : reply s p v a r n) : nat a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨w,hw,g⟩,_,_,ha,_⟩ := hr
  exact ⟨w,hw,(app_typed g ha).2⟩

theorem replyLength.length {s p v r n : M} (hr : replyLength s p v r n) : nat n := by
  obtain ⟨_,ha⟩ := hr
  exact ha.length

private theorem minNatural (h : M ⊨ zf) (P : M → Prop)
    (hd : (Set.univ : Set M).Definable₁ L {m | P m}) (ht : ∀ m, P m → nat m)
    (he : ∃ m, P m) : ∃ m, P m ∧ ∀ j, mem j m → ¬P j := by
  obtain ⟨w,hw⟩ := zf_omega h
  obtain ⟨T,hT⟩ := zf_separation h w hd
  have hmem {m : M} (hm : P m) : mem m T :=
    (hT m).mpr ⟨(hw.mem_iff _).mpr (ht m hm),hm⟩
  obtain ⟨u,hu⟩ := he
  obtain ⟨m,hm,hmin⟩ := zf_foundation h T ⟨u,hmem hu⟩
  exact ⟨m,((hT m).mp hm).2,fun j hj hp => hmin j hj (hmem hp)⟩

theorem admitsReply.least (h : M ⊨ zf) {s p v r : M} (hd : admitsReply s p v r) :
    ∃ a n, leastReply s p v a r n := by
  have dl : (Set.univ : Set M).Definable₁ L {n | replyLength s p v r n} :=
    parameters (M := M) (n := 4) (k := 1)
      (dreplyLength (α := Fin 4 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inr 0))
      ![s,p,v,r]
  obtain ⟨b,m,hb⟩ := hd
  obtain ⟨n,hn,hnmin⟩ := minNatural h (replyLength s p v r) dl
    (fun _ hl => hl.length) ⟨m,b,hb⟩
  have dm : (Set.univ : Set M).Definable₁ L {a | reply s p v a r n} :=
    parameters (M := M) (n := 5) (k := 1)
      (dreply (α := Fin 5 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inr 0) (.inl 3) (.inl 4))
      ![s,p,v,r,n]
  obtain ⟨a,ha,hamin⟩ := minNatural h (fun a => reply s p v a r n) dm
    (fun _ hr => hr.move_nat) hn
  exact ⟨a,n,ha,hnmin,hamin⟩

theorem leastReply.unique (h : M ⊨ zf) {s p v r a n b m : M}
    (ha : leastReply s p v a r n) (hb : leastReply s p v b r m) : a = b := by
  rcases compare_nat h ha.1.length hb.1.length with he | he | he
  · exact (ha.2.1 m he ⟨b,hb.1⟩).elim
  · subst m
    rcases compare_nat h ha.1.move_nat hb.1.move_nat with hba | hba | hba
    · exact (ha.2.2 b hba hb.1).elim
    · exact hba.symm
    · exact (hb.2.2 a hba ha.1).elim
  · exact (hb.2.1 n he ⟨a,ha.1⟩).elim

theorem leastReply.locality (h : M ⊨ zf) {s p v a r n x : M}
    (ha : leastReply s p v a r n) (he : agrees x r n) : leastReply s p v a x n := by
  refine ⟨ha.1.locality he,?_,fun b hba hb => ha.2.2 b hba (hb.locality (agrees_symm he))⟩
  rintro m hmn ⟨b,hb⟩
  have hem : agrees r x m :=
    agrees_shorten (agrees_symm he) (fun _ => ha.1.length.transitive h _ _ hmn)
  exact ha.2.1 m hmn ⟨b,hb.locality hem⟩

theorem replyAt.total (h : M ⊨ zf) (s p v r : M) : ∃! a, replyAt s p v r a := by
  by_cases hd : admitsReply s p v r
  · obtain ⟨a,n,ha⟩ := hd.least h
    refine ⟨a,Or.inl ⟨n,ha⟩,?_⟩
    rintro b (⟨m,hb⟩ | ⟨hne,_⟩)
    · exact hb.unique h ha
    · exact (hne hd).elim
  · obtain ⟨a,ha⟩ := zf_empty h
    refine ⟨a,Or.inr ⟨hd,ha⟩,?_⟩
    rintro b (⟨m,hb⟩ | ⟨_,hb⟩)
    · exact (hd ⟨b,m,hb.1⟩).elim
    · exact zf_zero_unique h hb ha

theorem pick.typed (h : M ⊨ zf) {s r w p a : M} (ha : pick s r w p a) : nat a := by
  obtain ⟨_,_,_,_,_,_,⟨_,hleast⟩ | ⟨_,hz⟩⟩ := ha
  · exact hleast.1.move_nat
  · exact zero.nat h hz

theorem pick_iff (h : M ⊨ zf) {s r w p a i k v : M} (hw : binary w)
    (hp : history p i) (hk : position i k) (hv : app w k v) :
    pick s r w p a ↔ replyAt s p v r a := by
  refine ⟨?_,fun ha => ⟨i,k,v,hp,hk,hv,ha⟩⟩
  rintro ⟨j,l,u,hj,hl,hu,ha⟩
  have ej := history_length h hj hp
  subst j
  obtain ⟨W,hW,hi,_⟩ := hp
  have el := (position_unique h (show nat i from ⟨W,hW,hi⟩)).unique hl hk
  subst l
  obtain ⟨_,_,_,_,gw⟩ := hw
  have eu := app_unique gw hu hv
  subst u
  exact ha

theorem pick.total (h : M ⊨ zf) {s r w p i : M} (hw : binary w) (hp : history p i) :
    ∃! a, pick s r w p a := by
  have hi : nat i := by
    obtain ⟨W,hW,hwi,_⟩ := hp
    exact ⟨W,hW,hwi⟩
  obtain ⟨k,hk,_⟩ := position_unique h hi
  have hnk : nat k := by
    obtain ⟨_,he,_⟩ := hk
    exact he.nat.1
  obtain ⟨W,hW,gw⟩ := hw.baire h
  obtain ⟨v,hv,_⟩ := gw.2 k ((hW.mem_iff _).mpr hnk)
  exact (existsUnique_congr (fun _ => pick_iff h hw hp hk hv)).mpr
    (replyAt.total h s p v r)

theorem zf_pick (h : M ⊨ zf) {s r w : M} (hw : binary w) :
    ∃ t, strategy t ∧ ∀ p i a, history p i → (app t p a ↔ pick s r w p a) := by
  obtain ⟨W,hW⟩ := zf_omega h
  obtain ⟨H,hH⟩ := CodeChoice.histories h
  have hd : (Set.univ : Set M).Definable₂ L {q | pickPair s r w q.1 q.2} :=
    parameters (M := M) (n := 3) (k := 2)
      (dpickPair (α := Fin 3 ⊕ Fin 2) (.inl 0) (.inl 1) (.inl 2) (.inr 0) (.inr 1))
      ![s,r,w]
  have ht : ∀ p, mem p H → ∃! a, pick s r w p a := by
    intro p hp
    obtain ⟨_,hpi⟩ := (hH p).mp hp
    exact pick.total h hw hpi
  obtain ⟨t,gt,et⟩ := CodeChoice.replaceGraph h H W (pick s r w) hd ht
    (fun _ _ _ ha => (hW.mem_iff _).mpr (ha.typed h))
  exact ⟨t,⟨W,H,hW,hH,gt⟩,fun p i a hp => et p a ((hH p).mpr ⟨i,hp⟩)⟩

theorem pick.valid (h : M ⊨ zf) {s r w p a i k v : M}
    (ha : pick s r w p a) (hw : binary w) (hp : history p i) (hk : position i k)
    (hv : app w k v) (hd : admitsReply s p v r) :
    ∃ n, reply s p v a r n ∧ ∀ x, agrees x r n → pick s x w p a := by
  rcases (pick_iff h hw hp hk hv).mp ha with ⟨n,hn⟩ | ⟨hne,_⟩
  · exact ⟨n,hn.1,fun x hx => ⟨i,k,v,hp,hk,hv,Or.inl ⟨n,hn.locality h hx⟩⟩⟩
  · exact (hne hd).elim

end IU822Internal
