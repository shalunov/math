import IU844Recursion

/-! A strictly increasing internal supply of turns of player I. -/
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {w a b c d e i j z o n m D : M}
set_option maxHeartbeats 7800000

theorem ZF.adjoin (zf : ZF M) (a x : M) :
    ∃ s, ∀ y, y ∈ᵐ s ↔ y ∈ᵐ a ∨ y = x := by
  obtain ⟨u,hu⟩ := zf.pairing x x
  obtain ⟨s,hs⟩ := zf.union₂ a u
  exact ⟨s,fun y => (hs y).trans (or_congr Iff.rfl ((hu y).trans (iff_of_eq (or_self _))))⟩

theorem emptyEquip (ea : EmptySet a) (eb : EmptySet b) : Equip a b :=
  ⟨a,⟨⟨⟨fun i h => absurd h (ea i),fun i h => absurd h (ea i)⟩,
    fun i _ h => absurd h (ea i)⟩, fun i h => absurd h (eb i)⟩,
    fun _ _ _ h => absurd h.choose_spec.1 (ea _)⟩

theorem Equip.extend (p : Equip a b) (zf : ZF M) (s : Succ a c) (hn : ¬ d ∈ᵐ b)
    (ins : ∀ y, y ∈ᵐ e ↔ y ∈ᵐ b ∨ y = d) : Equip c e := by
  obtain ⟨f,⟨mf,onto⟩,inj⟩ := p
  have mf' : Maps f a e :=
    ⟨mf.1,fun i k hi hk => (ins k).2 (.inl (mf.2 i k hi hk))⟩
  obtain ⟨g,mg,hg,app⟩ := zf.append mf' s ((ins d).2 (.inr rfl))
  refine ⟨g,⟨mg,?_⟩,?_⟩
  · intro y hy
    rcases (ins y).1 hy with h|rfl
    · obtain ⟨i,hi,k⟩ := onto y h
      exact ⟨i,s.sub i hi,(hg i hi y).2 k⟩
    · exact ⟨a,s.mem,app⟩
  · intro x y k hx hy
    rcases (s x).1 (mg.1.domain hx) with h|rfl <;>
      rcases (s y).1 (mg.1.domain hy) with t|rfl
    · exact inj x y k ((hg x h k).1 hx) ((hg y t k).1 hy)
    · have kb := mf.2 x k h ((hg x h k).1 hx)
      exact absurd (mg.1.unique hy app ▸ kb) hn
    · have kb := mf.2 y k t ((hg y t k).1 hy)
      exact absurd (mg.1.unique hx app ▸ kb) hn
    · rfl

theorem NAdd.nextTwo (h : NAdd i i n) (zf : ZF M) (s : Succ i j)
    (t : Succ n m) (u : Succ m d) : NAdd j j d := by
  obtain ⟨A,B,ds,un,ea,eb⟩ := h
  obtain ⟨P,hp⟩ := zf.adjoin A n
  obtain ⟨Q,hq⟩ := zf.adjoin B m
  have na : ¬ n ∈ᵐ A := fun g => zf.not_mem_self _ ((un n).2 (.inl g))
  have nb : ¬ n ∈ᵐ B := fun g => zf.not_mem_self _ ((un n).2 (.inr g))
  have mn : ¬ m ∈ᵐ n := zf.asymm t.mem
  have mb : ¬ m ∈ᵐ B := fun g => mn ((un m).2 (.inr g))
  refine ⟨P,Q,?_,?_,ea.extend zf s na hp,eb.extend zf s mb hq⟩
  · intro x hx hy
    rcases (hp x).1 hx with h|rfl <;> rcases (hq _).1 hy with k|e
    · exact ds x h k
    · subst x
      exact mn ((un _).2 (.inl h))
    · exact nb k
    · exact zf.not_mem_self _ ((t _).2 (.inr e.symm))
  · intro x
    rw [u x,t x,un x,hp x,hq x]
    simp only [or_assoc, or_left_comm, or_comm]

def DoubleRun (w D : M) : Prop :=
  Maps D w w ∧
    (∀ z, EmptySet z → App D z z) ∧
    ∀ i j a, i ∈ᵐ w → Succ i j → App D i a →
      ∃ b c, Succ a b ∧ Succ b c ∧ App D j c

def DoubleStep (n p k : M) : Prop :=
  (EmptySet n ∧ k = n) ∨ ∃ i a b, Succ i n ∧ App p i a ∧ Succ a b ∧ Succ b k

theorem ZF.succInject (zf : ZF M) (s : Succ a c) (t : Succ b c) : a = b := by
  rcases (t a).1 s.mem with h|e
  · rcases (s b).1 t.mem with k|e
    · exact absurd k (zf.asymm h)
    · exact e.symm
  · exact e

theorem ZF.doubleRun (zf : ZF M) (hw : Omega w) : ∃ D, DoubleRun w D := by
  have d : Internal₃ (M := M) DoubleStep := by
    intro α a b c ha hb hc
    unfold DoubleStep EmptySet Succ
    inside
  have rule : Rule w DoubleStep := by
    intro n s hn ms
    rcases zf.naturalCases hw hn with e|⟨i,_,si⟩
    · refine ⟨n,⟨hn,.inl ⟨e,rfl⟩⟩,?_⟩
      rintro y ⟨_,⟨_,r⟩|⟨a,_,_,r,_⟩⟩
      · exact r
      · exact absurd r.mem (e a)
    · obtain ⟨a,ha⟩ := ms.1.total si.mem
      obtain ⟨b,sb,hb⟩ := hw.1.2 a (ms.2 i a si.mem ha)
      obtain ⟨c,sc,hc⟩ := hw.1.2 b hb
      refine ⟨c,⟨hc,.inr ⟨i,a,b,si,ha,sb,sc⟩⟩,?_⟩
      rintro y ⟨_,⟨e,_⟩|⟨j,x,v,sj,app,sv,sy⟩⟩
      · exact absurd si.mem (e i)
      · obtain rfl := zf.succInject si sj
        obtain rfl := ms.1.unique ha app
        obtain rfl := zf.succUnique sb sv
        exact zf.succUnique sy sc
  obtain ⟨p,hp⟩ := rule.play zf hw d
  have step : ∀ n, n ∈ᵐ w → ∀ k, App p n k → DoubleStep n p k := by
    intro n hn k hk
    obtain ⟨s,ms,e⟩ := zf.initial hp.1 (zf.natSub hw hn)
    rcases hp.2 n s k hn ms e hk with h|⟨i,a,b,si,app,r⟩
    · exact .inl h
    · exact .inr ⟨i,a,b,si,(e i si.mem a).1 app,r⟩
  refine ⟨p,hp.1,?_,?_⟩
  · intro x ex
    have hx := zf.zmem hw ex
    obtain ⟨k,hk⟩ := hp.1.1.total hx
    rcases step x hx k hk with ⟨_,rfl⟩|⟨i,_,_,si,_⟩
    · exact hk
    · exact absurd si.mem (ex i)
  · intro i j a hi s ha
    have hj := zf.smem hw hi s
    obtain ⟨k,hk⟩ := hp.1.1.total hj
    rcases step j hj k hk with ⟨e,_⟩|⟨l,x,b,sl,app,sb,sk⟩
    · exact absurd s.mem (e i)
    · obtain rfl := zf.succInject s sl
      obtain rfl := hp.1.1.unique ha app
      exact ⟨b,k,sb,sk,hk⟩

end IU844
