import Refutation1634

/-! Maximal branches with witnesses, and the quotient by syntactic equality. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Syntax
open IU16410 IU16410.Hull

variable {T : Theory}

structure Branch (T : Theory) where
  has : Lit → Prop
  complete : ∀ q, has (q,true) ∨ has (q,false)
  avoid : ∀ {Δ}, Clash T Δ → (∀ l ∈ Δ, has l) → False
  henkin : ∀ p s, ¬has (.every p s,true) → ∃ t, has (ask (t::s) p,false)

abbrev Stage (T : Theory) := {Γ : List Lit // ¬Closed T Γ}
def Decides (q : Q) (Γ : List Lit) : Prop :=
  (q,true) ∈ Γ ∨ ((q,false) ∈ Γ ∧
    ∀ p s, q = Q.every p s → ∃ t, (ask (t::s) p,false) ∈ Γ)

theorem step (Γ : Stage T) (q : Q) : ∃ Δ : Stage T, Γ.val ⊆ Δ.val ∧ Decides q Δ.val := by
  by_cases hp : Closed T ((q,true)::Γ.val)
  · have hn : ¬Closed T ((q,false)::Γ.val) := fun d => Γ.property (.split q hp d)
    by_cases ex : ∃ p s, q = Q.every p s
    · obtain ⟨p,s,rfl⟩ := ex
      let l := (Q.every p s,false)
      let n := height (l::Γ.val)
      let a := (ask (.var n::s) p,false)
      have h : ¬Closed T (a::l::Γ.val) :=
        fun d => hn (.witness (List.mem_cons_self ..) n le_rfl d)
      refine ⟨⟨_,h⟩,fun _ e => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e),
        Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..),?_⟩⟩
      intro r u he
      cases he
      exact ⟨.var n,List.mem_cons_self ..⟩
    · exact ⟨⟨_,hn⟩,fun _ e => List.mem_cons_of_mem _ e,Or.inr ⟨List.mem_cons_self ..,
        fun p s h => (ex ⟨p,s,h⟩).elim⟩⟩
  · exact ⟨⟨_,hp⟩,fun _ e => List.mem_cons_of_mem _ e,Or.inl (List.mem_cons_self ..)⟩

theorem cofinal {D : Nat → List Lit} (inc : ∀ n, D n ⊆ D (n+1)) {i j : Nat}
    (h : i ≤ j) : D i ⊆ D j := by
  induction h with
  | refl => exact fun _ e => e
  | step _ ih => exact fun _ e => inc _ (ih e)

theorem bounded {D : Nat → List Lit} (inc : ∀ n, D n ⊆ D (n+1)) (Δ : List Lit)
    (h : ∀ l ∈ Δ, ∃ n, l ∈ D n) : ∃ n, Δ ⊆ D n := by
  induction Δ with
  | nil => exact ⟨0,by simp⟩
  | cons l Δ ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨i,hi⟩ := h.1
    obtain ⟨j,hj⟩ := ih h.2
    refine ⟨max i j,fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl|e
    · exact cofinal inc (Nat.le_max_left i j) hi
    · exact cofinal inc (Nat.le_max_right i j) (hj e)

theorem saturate (h : Con T) : Nonempty (Branch T) := by
  obtain ⟨e,he⟩ := (Set.countable_univ (α:=Q)).exists_eq_range ⟨.bot,trivial⟩
  let D : Nat → Stage T := Nat.rec (motive := fun _ => Stage T) ⟨[],h⟩
    (fun n Γ => (step Γ (e n)).choose)
  have inc (n) : (D n).val ⊆ (D (n+1)).val := (step (D n) (e n)).choose_spec.1
  have total (q) : ∃ n, Decides q (D n).val := by
    have hq : q ∈ Set.range e := he ▸ Set.mem_univ q
    obtain ⟨i,rfl⟩ := hq
    exact ⟨i+1,(step (D i) (e i)).choose_spec.2⟩
  refine ⟨⟨fun l => ∃ n, l ∈ (D n).val,?_,?_,?_⟩⟩
  · intro q
    obtain ⟨n,hp|hn⟩ := total q
    · exact .inl ⟨n,hp⟩
    · exact .inr ⟨n,hn.1⟩
  · intro Δ bad hh
    obtain ⟨n,sub⟩ := bounded (D:=fun n => (D n).val) inc Δ hh
    exact (D n).property (.close bad sub)
  · intro p s hp
    obtain ⟨n,u|v⟩ := total (.every p s)
    · exact (hp ⟨n,u⟩).elim
    obtain ⟨t,ht⟩ := v.2 p s rfl
    exact ⟨t,n,ht⟩

namespace Branch
variable (B : Branch T)

def yes (q : Q) := B.has (q,true)

theorem no (q : Q) : B.has (q,false) ↔ ¬B.yes q := by
  constructor
  · exact fun h k => B.avoid (.opposite q) (by simp [h,show B.has (q,true) from k])
  · exact fun h => (B.complete q).resolve_left h

theorem force {q : Q} {l : List Lit} (bad : Clash T ((q,false)::l))
    (h : ∀ a ∈ l, B.has a) : B.yes q :=
  Classical.byContradiction fun e => B.avoid bad (List.forall_mem_cons.mpr ⟨(B.no q).mpr e,h⟩)


theorem eq_refl (a) : B.yes (.eq a a) := B.force (.refl a) (by simp)
theorem eq_sym {a b} (h : B.yes (.eq a b)) : B.yes (.eq b a) := by
  by_contra n
  exact B.avoid (.sym a b) (by simp only [List.forall_mem_cons,B.no]; exact ⟨h,n,by simp⟩)
theorem eq_trans {a b c} (h : B.yes (.eq a b)) (k : B.yes (.eq b c)) :
    B.yes (.eq a c) := by
  by_contra n
  exact B.avoid (.trans a b c) (by simp only [List.forall_mem_cons,B.no]; exact ⟨h,k,n,by simp⟩)

def rel : Setoid Term where
  r a b := B.yes (.eq a b)
  iseqv := ⟨B.eq_refl,B.eq_sym,B.eq_trans⟩

theorem respect {a b c d} (h : B.yes (.eq a c)) (k : B.yes (.eq b d))
    (e : B.yes (.mem a b)) : B.yes (.mem c d) := by
  by_contra n
  exact B.avoid (.rel a b c d)
    (by simp only [List.forall_mem_cons,B.no]; exact ⟨h,k,e,n,by simp⟩)

def structureOf : Sets.{0} where
  obj := Quotient B.rel
  mem := Quotient.lift₂ (s₁:=B.rel) (s₂:=B.rel) (fun a b => B.yes (.mem a b))
    fun _ _ _ _ h k => propext ⟨B.respect h k,B.respect (B.eq_sym h) (B.eq_sym k)⟩
  empty := Quotient.mk B.rel .empty
  omega := Quotient.mk B.rel .omega
  omegaOne := Quotient.mk B.rel .omegaOne
  omegaTwo := Quotient.mk B.rel .omegaTwo
  K := Quotient.mk B.rel .K
  pair := Quotient.map₂ (sa:=B.rel) (sb:=B.rel) (sc:=B.rel) Term.pair (by
    intro a c h b d k
    change B.yes _
    by_contra n
    exact B.avoid (.pair a b c d)
      (by simp only [List.forall_mem_cons,B.no]; exact ⟨h,k,n,by simp⟩))
  app := Quotient.map₂ (sa:=B.rel) (sb:=B.rel) (sc:=B.rel) Term.app (by
    intro a c h b d k
    change B.yes _
    by_contra n
    exact B.avoid (.app a b c d)
      (by simp only [List.forall_mem_cons,B.no]; exact ⟨h,k,n,by simp⟩))
  sUnion := Quotient.map (sa:=B.rel) (sb:=B.rel) Term.union (by
    intro a b h
    change B.yes _
    by_contra n
    exact B.avoid (.union a b)
      (by simp only [List.forall_mem_cons,B.no]; exact ⟨h,n,by simp⟩))
  power := Quotient.map (sa:=B.rel) (sb:=B.rel) Term.power (by
    intro a b h
    change B.yes _
    by_contra n
    exact B.avoid (.power a b)
      (by simp only [List.forall_mem_cons,B.no]; exact ⟨h,n,by simp⟩))

end Branch
end IU1634.Syntax
