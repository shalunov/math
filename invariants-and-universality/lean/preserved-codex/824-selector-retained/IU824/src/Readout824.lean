import Semantics824
import Bijection824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
open IU16410
namespace Brief824
universe u v
variable {N : Sets.{u}} {M : Sets.{v}}
namespace ZF
open Syntax
variable (h : ZF M)
include h

theorem bool_choice {x : M.obj} (hx : M.mem x M.two) : x = M.empty ∨ x = M.one := by
  rcases (h.succ_iff M.one x).mp hx with e|e
  · exact .inr e
  · exact .inl (((h.succ_iff ..).mp e).resolve_right (h.empty_spec x))

theorem zero_ne_one : M.empty ≠ M.one := by
  intro e
  have p : M.mem M.empty M.one := (h.succ_iff ..).mpr (.inl rfl)
  exact h.empty_spec _ (e.symm ▸ p)

theorem bit_present {x y : M.obj} (hx : M.mem x M.two) (hy : M.mem y M.two)
    (e : x = M.one ↔ y = M.one) : x = y := by
  have a := h.bool_choice hx
  have b := h.bool_choice hy
  have c := h.zero_ne_one
  grind

theorem graph_ext {g f X Y : M.obj} (mg : M.Map g X Y) (mf : M.Map f X Y)
    (e : ∀ x, M.mem x X → M.app g x = M.app f x) : g = f := by
  apply h.ext
  intro t
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := mg.1 _ ht
    rw [e _ hx]
    exact (mf.2 _ hx).2
  · intro ht
    obtain ⟨x,hx,rfl⟩ := mf.1 _ ht
    rw [← e _ hx]
    exact (mg.2 _ hx).2

theorem bit_ext {g f : M.obj} (mg : real M g) (mf : real M f)
    (e : ∀ x, nat M x → (M.app g x = M.one ↔ M.app f x = M.one)) : g = f :=
  h.graph_ext mg mf fun x hx => h.bit_present (mg.2 _ hx).1 (mf.2 _ hx).1 (e x hx)

theorem cantor_exists : ∃ C, ∀ x, M.mem x C ↔ real M x := by
  obtain ⟨C,hC⟩ := h.separation (mapGraph 0 1 2) (push M.omega fun _ => M.two) (vectors M)
  refine ⟨C,fun x => ?_⟩
  rw [hC,mapGraph_ok h]
  refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
  apply (h.power_spec ..).mpr
  intro t ht
  obtain ⟨a,b,ha,hb,rfl⟩ := range_of_map hx ht
  exact h.ordered_in ha (h.lt_nat (h.succ_nat (h.succ_nat h.zero_nat)) hb)

theorem characteristic (p : Formula) (s : Nat → M.obj) :
    ∃ r, real M r ∧ ∀ k, nat M k → (M.app r k = M.one ↔ p.holds M.mem (push k s)) := by
  obtain ⟨A,spec⟩ := h.separation p s M.omega
  let q := either (both (.mem 1 2) (ord 0 1 3)) (both (neg (.mem 1 2)) (ord 0 1 4))
  let v := push A (push M.one fun _ => M.empty)
  have form : ∀ k t, q.holds M.mem (push t (push k v)) ↔
      (M.mem k A ∧ t = M.ordered k M.one) ∨ (¬ M.mem k A ∧ t = M.ordered k M.empty) := by
    intro k t
    simp only [q,v,either_ok,both_ok,mem_ok,neg_ok,ord_ok _ h,push]
  obtain ⟨r,hr⟩ := h.replacement q v M.omega (by
    intro k _
    by_cases e : M.mem k A
    · refine ⟨_,(form _ _).mpr (.inl ⟨e,rfl⟩),?_⟩
      intro t ht
      exact (((form _ _).mp ht).resolve_right fun l => l.1 e).2
    · refine ⟨_,(form _ _).mpr (.inr ⟨e,rfl⟩),?_⟩
      intro t ht
      exact (((form _ _).mp ht).resolve_left fun l => e l.1).2)
  have rel : ∀ k b, M.atPair r k b ↔ nat M k ∧
      ((M.mem k A ∧ b = M.one) ∨ (¬ M.mem k A ∧ b = M.empty)) := by
    intro k b
    constructor
    · intro rb
      obtain ⟨x,hx,ht⟩ := (hr _).mp rb
      rcases (form _ _).mp ht with ⟨a,e⟩ | ⟨a,e⟩
      · obtain ⟨rfl,rfl⟩ := h.ordered_inj e
        exact ⟨hx,.inl ⟨a,rfl⟩⟩
      · obtain ⟨rfl,rfl⟩ := h.ordered_inj e
        exact ⟨hx,.inr ⟨a,rfl⟩⟩
    · rintro ⟨hk,u⟩
      refine (hr _).mpr ⟨k,hk,(form _ _).mpr ?_⟩
      rcases u with ⟨a,rfl⟩ | ⟨a,rfl⟩
      · exact .inl ⟨a,rfl⟩
      · exact .inr ⟨a,rfl⟩
  have mr : real M r := by
    apply (h.map_via_cells ..).mpr
    constructor
    · intro t ht
      obtain ⟨k,hk,e⟩ := (hr _).mp ht
      rcases (form _ _).mp e with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact ⟨_,_,hk,(h.succ_iff M.one M.one).mpr (.inl rfl),rfl⟩
      · exact ⟨_,_,hk,h.zero_le (h.succ_nat h.zero_nat),rfl⟩
    · intro k hk
      by_cases e : M.mem k A
      · refine ⟨M.one,(rel ..).mpr ⟨hk,.inl ⟨e,rfl⟩⟩,?_⟩
        intro b hb
        exact (((rel ..).mp hb).2.resolve_right fun t => t.1 e).2
      · refine ⟨M.empty,(rel ..).mpr ⟨hk,.inr ⟨e,rfl⟩⟩,?_⟩
        intro b hb
        exact (((rel ..).mp hb).2.resolve_left fun t => e t.1).2
  refine ⟨r,mr,?_⟩
  intro k hk
  constructor
  · intro e
    have he := (mr.2 k hk).2
    rw [e] at he
    exact ((spec k).mp ((((rel _ _).mp he).2.resolve_right
      fun b => h.zero_ne_one b.2.symm).1)).2
  · intro e
    exact (h.fmap mr ((rel ..).mpr ⟨hk,.inl ⟨(spec k).mpr ⟨hk,e⟩,rfl⟩⟩)).2
end ZF

def reads (M : Sets.{u}) (p x y : M.obj) := real M y ∧
  ∀ k, nat M k → (M.app y k = M.one ↔ eval M p x x k)

namespace ZF
open Syntax
theorem read_value (h : ZF M) {p x : M.obj} (hp : code M p) (hx : real M x) :
    ∃ y, reads M p x y ∧ ∀ z, reads M p x z → z = y := by
  obtain ⟨V,_,hv⟩ := Circuit.all_tests h hp hx hx
  obtain ⟨y,hy,read⟩ := h.characteristic
    (someQ (both (index 2 3 1 0) (.mem 0 4))) (push M.omega (push M.two fun _ => V))
  have spec : reads M p x y := by
    refine ⟨hy,?_⟩
    intro k nk
    rw [read k nk,hv,some_ok]
    apply exists_congr
    intro t
    rw [both_ok,index_ok h _ _ _ _ _ rfl,mem_ok]
    rfl
  exact ⟨y,spec,fun _ z => h.bit_ext z.1 hy fun k nk => (z.2 k nk).trans (spec.2 k nk).symm⟩
end ZF
end Brief824
