import UnionReverse824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.UnionCode
open Indexed
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- Ordinary well-founded Borel expressions. Each node is a countable
union, a single complement, or a single coordinate cylinder. Empty unions
are allowed. The countable family of designated roots is part of the code. -/
def plain (L : Lists M) :=
  ∀ i,
    (∀ j, ¬ L.X i j ∧ ¬ L.Y i j ∧ ¬ L.neg i j) ∨
    (∃ a, ∀ j, ¬ L.X i j ∧ ¬ L.Y i j ∧ ¬ L.pos i j ∧ (L.neg i j ↔ j = a)) ∨
    (∃ a, ∀ j, (L.X i j ↔ j = a) ∧ ¬ L.Y i j ∧ ¬ L.pos i j ∧ ¬ L.neg i j) ∨
    (∃ a, ∀ j, ¬ L.X i j ∧ (L.Y i j ↔ j = a) ∧ ¬ L.pos i j ∧ ¬ L.neg i j)

def Borel (q : M.obj) := ordinary h q ∧ plain (decode h q)

theorem plain_expand (E : M.obj) : plain (expand h E) := by
  intro i
  obtain ⟨a,k,rfl⟩ := decompose h i
  have ne := numbers h
  by_cases c : a = three h
  · subst a
    obtain ⟨b,l,rfl⟩ := decompose h k
    by_cases z : b = zero h
    · subst b
      refine .inr (.inr (.inl ⟨l,fun j => ?_⟩))
      obtain ⟨d,t,rfl⟩ := decompose h j
      have f : M.mem (zero h).val M.two := h.zero_le (h.succ_nat h.zero_nat)
      simp only [expand,pair_eq,lift_iff,gate_ok]
      grind
    by_cases o : b = one h
    · subst b
      refine .inr (.inr (.inr ⟨l,fun j => ?_⟩))
      obtain ⟨d,t,rfl⟩ := decompose h j
      have f : M.mem (one h).val M.two := (h.succ_iff ..).mpr (.inl rfl)
      simp only [expand,pair_eq,lift_iff,gate_ok]
      grind
    · have ng := notbit h z o
      refine .inr (.inl ⟨pair h (four h) (pair h b l),fun j => ?_⟩)
      obtain ⟨d,t,rfl⟩ := decompose h j
      simp only [expand,pair_eq,lift_iff,gate_ok]
      grind
  · refine .inl (fun j => ?_)
    obtain ⟨d,t,rfl⟩ := decompose h j
    simp only [expand,pair_eq,lift_iff]
    grind

theorem to_plain {p : M.obj} (hp : code M p) :
    ∃ q, Borel h q ∧ ∀ x y, real M x → real M y → ∀ k : O M,
      (accepts (decode h q) x y k ↔ eval M p x y k.val) := by
  obtain ⟨E,w,re⟩ := readCode h hp
  obtain ⟨s,v⟩ := expanded h w
  obtain ⟨q,rq,eq⟩ := encode h s
  refine ⟨q,⟨⟨rq,eq.symm ▸ v⟩,eq.symm ▸ plain_expand h E⟩,?_⟩
  rw [eq]
  intro x y rx ry k
  obtain ⟨_,_,ev⟩ := compile h s v
  obtain ⟨W,sw,_⟩ := (ev x y rx ry).1
  obtain ⟨V,cv,vs⟩ := recovered h sw re
  rw [emitted h hp rx ry cv,vs]
  constructor
  · rintro ⟨U,su,j,oj,uj⟩
    change j = _ at oj
    rw [unique h v su sw,oj] at uj
    exact uj
  · exact fun b => ⟨W,sw,_,rfl,b⟩

theorem plain_iff (A : M.obj → M.obj → O M → Prop) :
    (∃ q, Borel h q ∧ ∀ x y, real M x → real M y → ∀ i,
      (accepts (decode h q) x y i ↔ A x y i)) ↔
    (∃ p, code M p ∧ ∀ x y, real M x → real M y → ∀ i : O M,
      (eval M p x y i.val ↔ A x y i)) := by
  constructor
  · rintro ⟨q,b,eq⟩
    obtain ⟨p,hp,e⟩ := compile h (stored_decode h b.1.1) b.1.2
    exact ⟨p,hp,fun x y rx ry i => ((e x y rx ry).2 i).symm.trans (eq x y rx ry i)⟩
  · rintro ⟨p,hp,eq⟩
    obtain ⟨q,b,e⟩ := to_plain h hp
    exact ⟨q,b,fun x y rx ry i => (e x y rx ry i).trans (eq x y rx ry i)⟩
end Brief824.UnionCode
