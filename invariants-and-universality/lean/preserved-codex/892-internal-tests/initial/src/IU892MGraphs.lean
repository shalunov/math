import IU892MObjects

/-! Internal graphs cut out by formulas, including the scripts used to extract real choices. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

abbrev Env2 (M : Type u) := (M ⊕ Unit) ⊕ Unit → M
abbrev par (x : M) : (M ⊕ Unit) ⊕ Unit := .inl (.inl x)
abbrev fstV : (M ⊕ Unit) ⊕ Unit := .inl (.inr ())
abbrev sndV : (M ⊕ Unit) ⊕ Unit := .inr ()
abbrev put (x y : M) : Env2 M := Sum.elim (Sum.elim id (fun _ => x)) (fun _ => y)

theorem D.rename {α β : Type*} {P : (α → M) → Prop} (h : D P) (k : α → β) :
    D (fun v : β → M => P (v ∘ k)) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ.relabel k,fun _ => Formula.realize_relabel.trans (hφ _)⟩

variable {a b p f x y : M}

theorem ZF.relation (Z : ZF M) (hp : ProductOf p a b) (P : Env2 M → Prop) (hP : D P) :
    ∃ g, Sub g p ∧ ∀ u v, Get g u v ↔ u ∈ₘ a ∧ v ∈ₘ b ∧ P (put u v) := by
  let lift : (M ⊕ Unit) ⊕ Unit → ((M ⊕ Unit) ⊕ Unit) ⊕ Unit :=
    Sum.map (Sum.map Sum.inl id) id
  obtain ⟨g,hg⟩ := Z.cut p (fun e =>
    ∃ u v, OP (e arg) u v ∧ P (Sum.elim (Sum.elim e (fun _ => u)) (fun _ => v) ∘ lift))
    (by
      apply D.ex; apply D.ex; apply D.conj
      · apply D.OP
      · have d := hP.rename lift
        have eq : ∀ e : ((M ⊕ Unit) ⊕ Unit) ⊕ Unit → M,
            Sum.elim (Sum.elim ((e ∘ Sum.inl) ∘ Sum.inl) (fun _ => (e ∘ Sum.inl) (.inr ())))
              (fun _ => e (.inr ())) = e := by
          intro e
          funext i
          rcases i with (i | _) | _ <;> rfl
        simpa only [eq] using d)
  have eval (s u v : M) :
      Sum.elim (Sum.elim (Sum.elim id (fun _ => s)) (fun _ => u)) (fun _ => v) ∘ lift =
        put u v := by
    funext i
    rcases i with (i | _) | _ <;> rfl
  refine ⟨g,fun s hs => ((hg s).mp hs).1,fun u v => ?_⟩
  constructor
  · rintro ⟨s,hs,hm⟩
    obtain ⟨hst,m,n,he,h⟩ := (hg s).mp hm
    obtain ⟨k,l,hk,hl,hkl⟩ := (hp s).mp hst
    obtain ⟨rfl,rfl⟩ := (hs.inj hkl)
    obtain ⟨rfl,rfl⟩ := (hs.inj he)
    exact ⟨hk,hl,by rw [eval] at h; exact h⟩
  · rintro ⟨hu,hv,h⟩
    obtain ⟨s,hs⟩ := Z.op u v
    exact ⟨s,hs,(hg s).mpr ⟨hp.get hu hv hs,u,v,hs,by rw [eval]; exact h⟩⟩

theorem ZF.makeMap (Z : ZF M) (a b : M) (P : Env2 M → Prop) (hP : D P)
    (ht : ∀ u, u ∈ₘ a → ∃! v, v ∈ₘ b ∧ P (put u v)) :
    ∃ g, MapTo g a b ∧ ∀ u v, Get g u v → P (put u v) := by
  obtain ⟨s,hs⟩ := Z.product a b
  obtain ⟨g,hg,h⟩ := Z.relation hs P hP
  refine ⟨g,⟨⟨?_,?_,?_⟩,fun u v e => ((h u v).mp e).2.1⟩,fun u v e => ((h u v).mp e).2.2⟩
  · intro t e
    obtain ⟨u,v,hu,_,hop⟩ := (hs t).mp (hg t e)
    exact ⟨u,v,hu,hop⟩
  · intro u hu
    obtain ⟨v,hv,_⟩ := ht u hu
    exact ⟨v,(h u v).mpr ⟨hu,hv⟩⟩
  · intro u v w hv hw
    exact (ht u ((h u v).mp hv).1).unique ((h u v).mp hv).2 ((h u w).mp hw).2

theorem ZF.mapExt (Z : ZF M) {g : M} (hf : Graph f a) (hg : Graph g a)
    (h : ∀ i, i ∈ₘ a → SameAt f g i) : f = g := by
  have sub {F G : M} (hF : Graph F a) (hG : Graph G a)
      (he : ∀ i, i ∈ₘ a → SameAt F G i) : Sub F G := by
    intro s hs
    obtain ⟨i,u,hi,hop⟩ := hF.1 s hs
    obtain ⟨v,t,ht,hm⟩ := hG.2.1 i hi
    have hv := he i hi u v ⟨s,hop,hs⟩ ⟨t,ht,hm⟩
    subst v
    exact Z.uniqOp ht hop ▸ hm
  exact Z.ext fun t => ⟨sub hf hg h t,
    sub hg hf (fun i hi u v g f => (h i hi v u f g).symm) t⟩

def ConstScript (f w k : M) := ∀ i, i ∈ₘ w → Get f i k

theorem D.ConstScript {α : Type*} (f w k : α) :
    D fun v : α → M => ConstScript (v f) (v w) (v k) := by
  unfold IU.SmallTests.ConstScript
  apply D.all; apply D.imp; apply D.atom; apply D.Get

theorem ZF.constScript (Z : ZF M) {w k : M} (hk : k ∈ₘ w) :
    ∃! f, MapTo f w w ∧ ConstScript f w k := by
  obtain ⟨f,hf,h⟩ := Z.makeMap w w (fun e => e sndV = e (par k))
    (by apply D.eq) (fun _ _ => ⟨k,⟨hk,rfl⟩,fun _ t => t.2⟩)
  have hh : ConstScript f w k := by
    intro i hi
    obtain ⟨v,hv⟩ := hf.total hi
    exact (show v = k from h _ _ hv) ▸ hv
  refine ⟨f,⟨hf,hh⟩,?_⟩
  rintro g ⟨hg,he⟩
  apply Z.mapExt hg.1 hf.1
  exact fun i hi _ _ h₁ h₂ => (hg.single h₁ (he i hi)).trans (hf.single (hh i hi) h₂)

end IU.SmallTests
