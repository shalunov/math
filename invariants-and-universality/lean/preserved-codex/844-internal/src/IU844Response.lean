import IU844Turns

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w A S p q i k : M} {R : M → M → M → Prop} {first : Prop}
set_option maxHeartbeats 8200000

theorem Run.initial (h : Run w R w p) (zf : ZF M) (hw : Omega w) (hi : i ∈ᵐ w) :
    ∃ t, Run w R i t ∧ PrefixEq t p i := by
  obtain ⟨t,mt,e⟩ := zf.initial h.1 (zf.natSub hw hi)
  refine ⟨t,⟨mt,?_⟩,e⟩
  intro n s a hn ms eq app
  exact h.2 n s a (zf.natSub hw hi n hn) ms
    (eq.trans (e.shorten (zf.transitiveNat hw hi n hn))) ((e n hn a).1 app)

theorem Rule.unique (rule : Rule w R) (zf : ZF M) (hw : Omega w)
    (r : Run w R w p) (s : Run w R w q) : p = q := by
  apply zf.graph_ext r.1.1 s.1.1
  intro i hi k
  obtain ⟨n,e,hn⟩ := hw.1.2 i hi
  obtain ⟨u,hu,eu⟩ := r.initial zf hw hn
  obtain ⟨v,hv,ev⟩ := s.initial zf hw hn
  exact (eu i e.mem k).symm.trans
    ((rule.agree zf hw hn hn hu hv e.mem e.mem k).trans (ev i e.mem k))

theorem FO.turn (w : M) (first : Prop) : Internal₁ (fun i => Even w i ↔ first) := by
  intro α x hx
  by_cases hf : first
  · simpa only [hf,iff_true] using FO.even w hx
  · simpa only [hf,iff_false] using FO.neg (FO.even w hx)

def Response (w S : M) (first : Prop) (r : M → M → Prop) (i h k : M) : Prop :=
  ((Even w i ↔ first) → App S h k) ∧ (¬ (Even w i ↔ first) → r i k)

theorem response_internal (w S : M) (first : Prop) {r : M → M → Prop} (dr : Internal₂ r) :
    Internal₃ (Response w S first r) := by
  intro α i s k hi hs hk
  unfold Response
  exact FO.conj (FO.imp (FO.turn w first hi) (FO.app (FO.const S) hs hk))
    (FO.imp (FO.neg (FO.turn w first hi)) (dr hi hk))

theorem Wins.respond (h : Wins w A S first) (zf : ZF M) (hw : Omega w)
    {r : M → M → Prop} (dr : Internal₂ r)
    (tr : ∀ n, n ∈ᵐ w → ∃! k, k ∈ᵐ w ∧ r n k) :
    ∃! p, Run w (Response w S first r) w p := by
  obtain ⟨⟨H,hH,hS⟩,_⟩ := h
  have rule : Rule w (Response w S first r) := by
    intro n s hn ms
    by_cases turn : Even w n ↔ first
    · have sh := (hH s).2 ⟨n,hn,ms⟩
      obtain ⟨k,hk,un⟩ := hS.1.2 s sh
      exact ⟨k,⟨hS.2 s k sh hk,fun _ => hk,fun h' => absurd turn h'⟩,
        fun y hy => un y (hy.2.1 turn)⟩
    · obtain ⟨k,⟨kw,hk⟩,un⟩ := tr n hn
      exact ⟨k,⟨kw,fun h' => absurd h' turn,fun _ => hk⟩,
        fun y hy => un y ⟨hy.1,hy.2.2 turn⟩⟩
  obtain ⟨p,hp⟩ := rule.play zf hw (response_internal w S first dr)
  exact ⟨p,hp,fun q hq => rule.unique zf hw hq hp⟩

theorem Run.follows {r : M → M → Prop} (hp : Run w (Response w S first r) w p)
    (hs : Wins w A S first) : Follows w S p first := by
  intro i hi turn s ms e k hk
  obtain ⟨j,hj⟩ := hp.1.1.total hi
  obtain ⟨_,_,hS⟩ := hs.1
  obtain rfl := hS.1.unique hk ((hp.2 i s j hi ms e hj).1 turn)
  exact hj

theorem Run.opponent {r : M → M → Prop} (hp : Run w (Response w S first r) w p)
    (zf : ZF M) (hw : Omega w) (hi : i ∈ᵐ w)
    (turn : ¬ (Even w i ↔ first)) (app : App p i k) : r i k := by
  obtain ⟨s,ms,eq⟩ := zf.initial hp.1 (zf.natSub hw hi)
  exact (hp.2 i s k hi ms eq app).2 turn

def FixedPlay (w S n p : M) : Prop := Run w (Response w S True (fun _ k => k = n)) w p

theorem Wins.constantBank (h : Wins w A S True) (zf : ZF M) (hw : Omega w) :
    ∃ P, Graph P w ∧ ∀ n p, App P n p ↔ n ∈ᵐ w ∧ FixedPlay w S n p := by
  refine zf.graphOf (FixedPlay w S) w ?_ ?_
  · intro α x y hx hy
    unfold FixedPlay Run Response
    simp only [iff_true]
    repeat' first | apply FO.even | apply FO.maps | apply FO.pref | in_step
  · intro n hn
    have dr : Internal₂ (fun _ k => k = n) := by
      intro α x y _ hy
      exact FO.eq hy (FO.const _)
    exact h.respond zf hw dr fun _ _ => ⟨n,⟨hn,rfl⟩,fun _ hk => hk.2⟩

end IU844
