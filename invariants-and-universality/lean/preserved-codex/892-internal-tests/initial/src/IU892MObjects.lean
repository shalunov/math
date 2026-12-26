import IU892MStatement

/-! Existence of the actual internal carriers and records by ZF. The
comprehension operations take formula certificates, including at omega. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

abbrev Env (M : Type u) := M ⊕ Unit → M
abbrev param (x : M) : M ⊕ Unit := .inl x
abbrev arg : M ⊕ Unit := .inr ()

variable {a b c d x y z f p t w : M}

theorem OP.left (h : OP p x y) (a : M) :
    (∀ u, u ∈ₘ p → a ∈ₘ u) ↔ a = x := by
  obtain ⟨s,r,hs,hr,hp⟩ := h
  constructor
  · exact fun k => (hs a).mp (k s ((hp s).mpr (.inl rfl)))
  · rintro rfl u hu
    rcases (hp u).mp hu with rfl | rfl
    · exact (hs _).mpr rfl
    · exact (hr _).mpr (.inl rfl)

theorem OP.both (h : OP p x y) (a : M) :
    (∃ u, u ∈ₘ p ∧ a ∈ₘ u) ↔ (a = x ∨ a = y) := by
  obtain ⟨s,r,hs,hr,hp⟩ := h
  constructor
  · rintro ⟨u,hu,ha⟩
    rcases (hp u).mp hu with rfl | rfl
    · exact .inl ((hs _).mp ha)
    · exact (hr _).mp ha
  · exact fun k => ⟨r, (hp r).mpr (.inr rfl), (hr _).mpr k⟩

theorem OP.inj (h : OP p x y) (k : OP p a b) : x = a ∧ y = b := by
  have hx := (k.left x).mp ((h.left x).mpr rfl)
  refine ⟨hx, ?_⟩
  subst a
  rcases (k.both y).mp ((h.both y).mpr (.inr rfl)) with rfl | e
  · rcases (h.both b).mp ((k.both b).mpr (.inr rfl)) with e | e <;> exact e.symm
  · exact e

theorem ProductOf.get (h : ProductOf p a b) (hx : x ∈ₘ a) (hy : y ∈ₘ b)
    (he : OP t x y) : t ∈ₘ p := (h _).mpr ⟨x,y,hx,hy,he⟩

theorem Graph.domain (h : Graph f a) (g : Get f x y) : x ∈ₘ a := by
  obtain ⟨s,hs,hf⟩ := g
  obtain ⟨b,c,hb,hk⟩ := h.1 _ hf
  exact (hk.inj hs).1 ▸ hb

theorem MapTo.range (h : MapTo f a b) (g : Get f x y) : y ∈ₘ b := h.2 _ _ g

theorem MapTo.total (h : MapTo f a b) (hx : x ∈ₘ a) : ∃ y, Get f x y := h.1.2.1 _ hx

theorem MapTo.single (h : MapTo f a b) (g : Get f x y) (k : Get f x z) : y = z :=
  h.1.2.2 _ _ _ g k

namespace ZF
variable (Z : ZF M)
include Z

theorem cut (a : M) (P : Env M → Prop) (hd : D P) :
    ∃ b, ∀ x, x ∈ₘ b ↔ x ∈ₘ a ∧ P (Sum.elim id (fun _ => x)) :=
  Z.sep _ _ hd.one

theorem uniqEmpty (h : EmptySet x) (k : EmptySet y) : x = y :=
  Z.ext fun a => iff_of_false (h a) (k a)

theorem sing (x : M) : ∃ s, Singleton s x := by
  obtain ⟨s,hs⟩ := Z.pair x x
  exact ⟨s, fun a => (hs a).trans (Iff.of_eq (or_self _))⟩

theorem op (x y : M) : ∃ p, OP p x y := by
  obtain ⟨s,hs⟩ := Z.sing x
  obtain ⟨d,hd⟩ := Z.pair x y
  obtain ⟨p,hp⟩ := Z.pair s d
  exact ⟨p,s,d,hs,hd,hp⟩

theorem uniqOp {q : M} (h : OP p x y) (k : OP q x y) : p = q := by
  obtain ⟨s,d,hs,hd,hp⟩ := h
  obtain ⟨t,e,ht,he,hq⟩ := k
  have es : s = t := Z.ext fun a => (hs a).trans (ht a).symm
  have ed : d = e := Z.ext fun a => (hd a).trans (he a).symm
  subst t e
  exact Z.ext fun a => (hp a).trans (hq a).symm

theorem join (a b : M) : ∃ t, JoinSet t a b := by
  obtain ⟨p,hp⟩ := Z.pair a b
  obtain ⟨s,hs⟩ := Z.union p
  refine ⟨s,fun x => (hs x).trans ?_⟩
  constructor
  · rintro ⟨y,hy,hx⟩
    rcases (hp y).mp hy with rfl | rfl
    · exact .inl hx
    · exact .inr hx
  · rintro (ha|hb)
    · exact ⟨a,(hp a).mpr (.inl rfl),ha⟩
    · exact ⟨b,(hp b).mpr (.inr rfl),hb⟩

theorem succ (a : M) : ∃ t, Succ t a := by
  obtain ⟨b,hb⟩ := Z.sing a
  obtain ⟨t,ht⟩ := Z.join a b
  exact ⟨t,fun i => (ht i).trans (or_congr Iff.rfl (hb i))⟩

theorem bin : ∃ b : M, Binary b := by
  obtain ⟨z,hz⟩ := Z.empty
  obtain ⟨o,ho⟩ := Z.succ z
  obtain ⟨b,hb⟩ := Z.succ o
  exact ⟨b,z,o,hz,ho,hb⟩

theorem product (a b : M) : ∃ p, ProductOf p a b := by
  obtain ⟨s,hs⟩ := Z.join a b
  obtain ⟨u,hu⟩ := Z.power s
  obtain ⟨v,hv⟩ := Z.power u
  obtain ⟨p,hp⟩ := Z.cut v (fun e => ∃ x y, x ∈ₘ e (param a) ∧ y ∈ₘ e (param b) ∧
    OP (e arg) x y) (by
      apply D.ex; apply D.ex; apply D.conj; apply D.atom
      apply D.conj; apply D.atom; apply D.OP)
  refine ⟨p,fun t => (hp t).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨x,y,hx,hy,r,d,hr,hd,ht⟩ := h
  have xs := (hs x).mpr (.inl hx)
  have ys := (hs y).mpr (.inr hy)
  apply (hv t).mpr
  intro i hi
  apply (hu i).mpr
  intro j hj
  rcases (ht i).mp hi with rfl | rfl
  · exact (hr j).mp hj ▸ xs
  · rcases (hd j).mp hj with rfl | rfl
    · exact xs
    · exact ys

theorem maps (a b : M) : ∃ r, PowerOf r a b := by
  obtain ⟨p,hp⟩ := Z.product a b
  obtain ⟨v,hv⟩ := Z.power p
  obtain ⟨r,hr⟩ := Z.cut v (fun e => MapTo (e arg) (e (param a)) (e (param b))) (by apply D.MapTo)
  refine ⟨r,fun f => (hr f).trans ⟨And.right,fun h => ⟨(hv f).mpr ?_,h⟩⟩⟩
  change MapTo f a b at h
  intro t ht
  obtain ⟨x,y,hx,hxy⟩ := h.1.1 t ht
  exact hp.get hx (h.range ⟨t,hxy,ht⟩) hxy

theorem cantor (w : M) : ∃ c, CantorSpace c w := by
  obtain ⟨b,hb⟩ := Z.bin
  obtain ⟨c,hc⟩ := Z.maps w b
  exact ⟨c,b,hb,hc⟩

theorem omega : ∃ w : M, Omega w := by
  obtain ⟨a,ha⟩ := Z.infinity
  obtain ⟨w,hw⟩ := Z.cut a (fun e => ∀ b, InductiveSet b → e arg ∈ₘ b) (by
    apply D.all; apply D.imp; apply D.InductiveSet; apply D.atom)
  refine ⟨w,⟨?_,?_⟩,fun b hb i hi => ((hw i).mp hi).2 b hb⟩
  · obtain ⟨z,hz,hza⟩ := ha.1
    refine ⟨z,hz,(hw z).mpr ⟨hza,fun b hb => ?_⟩⟩
    obtain ⟨y,hy,hyb⟩ := hb.1
    exact Z.uniqEmpty hy hz ▸ hyb
  · intro i s hi hs
    obtain ⟨hia,h⟩ := (hw i).mp hi
    exact (hw s).mpr ⟨ha.2 i s hia hs,fun b hb => hb.2 i s (h b hb) hs⟩

end ZF
end IU.SmallTests
