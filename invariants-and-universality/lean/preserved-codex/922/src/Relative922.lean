import Reads922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Numerical

open JPCube.Effective (Ar Fn RealVar)
open Computable
variable {α β : Type} [Primcodable α] [Primcodable β]
  {d p q : α → Prop} {f : β → α} {b : β → Prop}

def Rel (d p : α → Prop) := ∃ a, Low a ∧ ∀ i, d i → (a i ↔ p i)

structure Two (d p : α → Prop) : Prop where
  pos : Rel d p
  neg : Rel d (fun i => ¬p i)

theorem Rel.congr (h : Rel d p) (e : ∀ i, d i → (p i ↔ q i)) : Rel d q := by
  obtain ⟨a,u,v⟩ := h
  exact ⟨a,u,fun i hi => (v i hi).trans (e i hi)⟩

theorem Rel.sub (h : Rel d p) (hf : Computable f) (hd : ∀ i, b i → d (f i)) :
    Rel b (fun i => p (f i)) := by
  obtain ⟨a,u,v⟩ := h
  exact ⟨_,u.sub hf,fun i hi => v _ (hd i hi)⟩

theorem Rel.and (h : Rel d p) (g : Rel d q) : Rel d (fun i => p i ∧ q i) := by
  obtain ⟨_,u,v⟩ := h
  obtain ⟨_,s,t⟩ := g
  exact ⟨_,u.and s,fun i hi => and_congr (v i hi) (t i hi)⟩

theorem Rel.or (h : Rel d p) (g : Rel d q) : Rel d (fun i => p i ∨ q i) := by
  obtain ⟨_,u,v⟩ := h
  obtain ⟨_,s,t⟩ := g
  exact ⟨_,u.or s,fun i hi => or_congr (v i hi) (t i hi)⟩

theorem Rel.all {P : α → β → Prop} (h : Rel (fun i : α × β => d i.1)
    (fun i => P i.1 i.2)) : Rel d (fun i => ∀ j, P i j) := by
  obtain ⟨a,u,v⟩ := h
  exact ⟨_,Low.all (s := fun i j => a (i,j)) u,fun i hi => forall_congr' fun j => v _ hi⟩

theorem Rel.ex {P : α → β → Prop} (h : Rel (fun i : α × β => d i.1)
    (fun i => P i.1 i.2)) : Rel d (fun i => ∃ j, P i j) := by
  obtain ⟨a,u,v⟩ := h
  exact ⟨_,Low.ex (s := fun i j => a (i,j)) u,fun i hi => exists_congr fun j => v _ hi⟩

theorem Rel.high (h : Rel d (fun i => ¬p i)) (hd : High d) : High (fun i => d i ∧ p i) := by
  obtain ⟨a,u,v⟩ := h
  exact (hd.and u.neg).iff fun i => and_congr_right fun hi =>
    (not_congr (v i hi)).trans not_not

theorem Two.sub (h : Two d p) (hf : Computable f) (hd : ∀ i, b i → d (f i)) :
    Two b (fun i => p (f i)) := ⟨h.pos.sub hf hd,h.neg.sub hf hd⟩

theorem Two.atom (h : ComputablePred p) : Two d p :=
  ⟨⟨_,Low.atom h,fun _ _ => Iff.rfl⟩,⟨_,Low.atom h.not,fun _ _ => Iff.rfl⟩⟩

theorem Two.and (h : Two d p) (g : Two d q) : Two d (fun i => p i ∧ q i) :=
  ⟨h.pos.and g.pos,(h.neg.or g.neg).congr fun _ _ => not_and_or.symm⟩

theorem Two.or (h : Two d p) (g : Two d q) : Two d (fun i => p i ∨ q i) :=
  ⟨h.pos.or g.pos,(h.neg.and g.neg).congr fun _ _ => not_or.symm⟩

theorem Two.imp (h : Two d p) (g : Two d q) : Two d (fun i => p i → q i) :=
  ⟨(h.neg.or g.pos).congr (fun _ _ => imp_iff_not_or.symm),
    (h.pos.and g.neg).congr fun _ _ => not_imp.symm⟩

theorem Two.all {P : α → β → Prop} (h : Two (fun i : α × β => d i.1)
    (fun i => P i.1 i.2)) : Two d (fun i => ∀ j, P i j) :=
  ⟨Rel.all h.pos,(Rel.ex (P := fun i j => ¬P i j) h.neg).congr fun _ _ => not_forall.symm⟩

theorem Two.ex {P : α → β → Prop} (h : Two (fun i : α × β => d i.1)
    (fun i => P i.1 i.2)) : Two d (fun i => ∃ j, P i j) :=
  ⟨Rel.ex h.pos,(Rel.all (P := fun i j => ¬P i j) h.neg).congr fun _ _ => not_exists.symm⟩

theorem Two.same {p q : α → Prop} (h : Two d p) (e : ∀ i, d i → (p i ↔ q i)) : Two d q :=
  ⟨h.pos.congr e,h.neg.congr fun i hi => not_congr (e i hi)⟩

theorem Two.digit {a i j : α → ℕ} (ha : Computable a) (hi : Computable i)
    (hj : Computable j) (v : ∀ u, d u → Good (a u)) :
    Two d (fun u => read (a u) (i u) = j u) := by
  have c := ha.pair (hi.pair hj)
  refine ⟨⟨_,(mark_low true).sub c,fun u g => digit_iff (v u g) _ _⟩,
    ⟨_,(mark_low false).sub c,fun u g => ?_⟩⟩
  have h := named (v u g)
  exact (negative h.1 _).symm.trans (not_congr (h.2 _ _))

theorem Two.eqread {a b i j : α → ℕ} (ha : Computable a) (hb : Computable b)
    (hi : Computable i) (hj : Computable j) (h : ∀ u, d u → Good (a u) ∧ Good (b u)) :
    Two d (fun u => read (a u) (i u) = read (b u) (j u)) := by
  have f : Two d (fun u => ∃ s, read (a u) (i u) = s ∧ read (b u) (j u) = s) := by
    apply Two.ex
    exact (Two.digit (ha.comp fst) (hi.comp fst) snd (fun _ g => (h _ g).1)).and
      (Two.digit (hb.comp fst) (hj.comp fst) snd (fun _ g => (h _ g).2))
  exact f.same fun _ _ => by simp [eq_comm]

theorem clipped {n : ℕ} (g : Masked n) (i : ℕ) : tag (untag (read n i)) = read n i := by
  have f := congrFun (retag g) i
  simpa only [tags,condOf,pair_unpair] using f

theorem Two.bits {a b i j : α → ℕ} (ha : Computable a) (hb : Computable b)
    (hi : Computable i) (hj : Computable j) (h : ∀ u, d u → Masked (a u) ∧ Masked (b u)) :
    Two d (fun u => untag (read (a u) (i u)) = untag (read (b u) (j u))) := by
  apply (Two.eqread ha hb hi hj (d := d) (fun _ g => ⟨(h _ g).1.1,(h _ g).2.1⟩)).same
  intro u g
  exact ⟨fun e => congrArg untag e,fun e => by
    simpa only [clipped (h u g).1,clipped (h u g).2] using congrArg tag e⟩

theorem Two.hole {a i : α → ℕ} (ha : Computable a) (hi : Computable i)
    (h : ∀ u, d u → Masked (a u)) :
    Two d (fun u => untag (read (a u) (i u)) = none) := by
  apply (Two.digit ha hi (const 0) (d := d) (fun _ g => (h _ g).1)).same
  intro u _
  simp [untag]

end Numerical
end IU922
