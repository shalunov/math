import IU1083GroundSyntax

/-! Finite scheme tools. Collection followed by a single separation suffices
for the exact range of a definable functional relation. -/
noncomputable section
namespace IU1083.FO
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
variable {M : Z} {n : ℕ}

def nilEnv : Env 0 := Fin.elim0
theorem nilIn : In M nilEnv := fun i => i.elim0

namespace Represented
theorem lookupId (n : ℕ) : Lookup (fun e : Env n => List.ofFn e) n := by
  intro i hi
  exact ⟨⟨i,hi⟩,fun e => by simp [List.getD_eq_getElem?_getD,hi]⟩

theorem sub {k : ℕ} {p : Z → Env n → Prop} (h : Represented p)
    (f : Env k → Env n) (hf : ∀ i, ∃ j, ∀ e, f e i = e j) :
    Represented (fun M e => p M (f e)) := by
  obtain ⟨a,ha⟩ := h
  choose j hj using hf
  have hl : Lookup (fun e => List.ofFn (f e)) n := by
    intro i hi
    obtain ⟨l,hl⟩ := lookupId n i hi
    exact ⟨j l,fun e => (hl (f e)).trans (hj l e)⟩
  have u := Sentences.translate_ok a Fin.val n (fun i => i.isLt)
  refine (formula _ u.1 hl).change fun M b e he => ?_
  have hv : In M (f e) := fun i => by rw [hj]; exact he _
  suffices eq : (Sentences.translate a Fin.val).eval M (List.ofFn (f e)) ↔ sat M a (f e)
    from eq.trans (ha _ b _ hv)
  generalize f e = v
  clear * - M a v
  induction a with
  | mem i j | eq i j =>
    simp [Sentences.translate,Formula.eval,Term.eval,sat,List.getD_eq_getElem?_getD]
  | conj a b u w => exact and_congr (u _) (w _)
  | neg a u => exact not_congr (u _)
  | ex a u =>
    have hρ {m : ℕ} : Sentences.liftVar (Fin.val (n := m)) = Fin.val := by
      funext i
      cases i using Fin.cases <;> simp [Sentences.liftVar]
    rw [Sentences.translate,hρ,Formula.eval,sat]
    exact exists_congr fun x => and_congr_right fun _ => by simpa using u (Fin.cons x v)

theorem sep {p : Z → Env (n+1) → Prop} (h : Represented p) :
    ∀ᶠ M in finiteZFC, ∀ (e : Env n), In M e → ∀ x ∈ M,
      x.sep (fun z => p M (Fin.cons z e)) ∈ M := by
  obtain ⟨a,k⟩ := h
  filter_upwards [basic,instance_holds (.sep a)] with M b s e he x hx
  have eq : x.sep (fun z => p M (Fin.cons z e)) =
      x.sep (fun z => sat M a (Fin.cons z e)) := by
    apply ZFSet.ext
    intro z
    rw [mem_sep,mem_sep]
    exact and_congr_right fun hz => (k M b _ (he.push (b.trans.mem_trans hz hx))).symm
  rw [eq]
  exact s e he x hx

theorem coll {p : Z → Env (n+2) → Prop} (h : Represented p) :
    ∀ᶠ M in finiteZFC, ∀ (e : Env n), In M e → ∀ x ∈ M,
    ∃ y ∈ M, ∀ z ∈ x, (∃ w ∈ M, p M (Fin.cons w (Fin.cons z e))) →
      ∃ w ∈ y, p M (Fin.cons w (Fin.cons z e)) := by
  obtain ⟨a,k⟩ := h
  filter_upwards [basic,instance_holds (.coll a)] with M b s e he x hx
  obtain ⟨y,hy,h⟩ := s e he x hx
  refine ⟨y,hy,fun z hz => ?_⟩
  have hv := he.push (b.trans.mem_trans hz hx)
  rintro ⟨w,hw,t⟩
  obtain ⟨v,hv',l⟩ := h z hz ⟨w,hw,(k M b _ (hv.push hw)).mpr t⟩
  exact ⟨_,hv',(k M b _ (hv.push (b.trans.mem_trans hv' hy))).mp l⟩

def Replacement (M : Z) (p : Z → Z → Prop) :=
  ∀ x ∈ M, (∀ z ∈ x, ∃ w ∈ M, p z w ∧ ∀ v ∈ M, p z v → v = w) →
    ∃ y ∈ M, ∀ w ∈ M, w ∈ y ↔ ∃ z ∈ x, p z w

theorem image {p : Z → Env (n+2) → Prop} (h : Represented p) :
    ∀ᶠ M in finiteZFC, ∀ (e : Env n), In M e →
    Replacement M (fun z w => p M (Fin.cons w (Fin.cons z e))) := by
  have h' : Represented (fun M (a : Env (n+2)) =>
      ∃ z ∈ M, z ∈ a (Fin.succ 0) ∧ p M (Fin.cons (a 0)
        (Fin.cons z (Fin.tail (Fin.tail a))))) := by
    apply some
    apply both
    · apply member
    apply sub h
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨Fin.succ 0,fun _ => rfl⟩
    | succ i =>
      cases i using Fin.cases with
      | zero => exact ⟨0,fun _ => rfl⟩
      | succ i => exact ⟨i.succ.succ.succ,fun _ => rfl⟩
  filter_upwards [basic,h.coll,h'.sep] with M b c s e he x hx f
  obtain ⟨y,hy,g⟩ := c _ he x hx
  have hs := s _ (he.push hx) _ hy
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.tail_cons] at hs
  refine ⟨_,hs,fun w hw => ?_⟩
  rw [mem_sep]
  constructor
  · exact fun ⟨_,z,_,hz,k⟩ => ⟨z,hz,k⟩
  · rintro ⟨z,hz,t⟩
    obtain ⟨v,hv,u⟩ := g z hz ⟨_,hw,t⟩
    obtain ⟨r,_,_,uniq⟩ := f z hz
    have eq := (uniq w hw t).trans (uniq v (b.trans.mem_trans hv hy) u).symm
    exact ⟨eq.symm ▸ hv,z,b.trans.mem_trans hz hx,hz,t⟩

theorem separate_eval (a : Formula) (ha : a.Scoped (n+1)) :
    ∀ᶠ M in finiteZFC, ∀ (e : Env n), In M e → ∀ x ∈ M,
      ∃ y ∈ M, ∀ z ∈ M, z ∈ y ↔ z ∈ x ∧ a.eval M (z :: List.ofFn e) := by
  filter_upwards [(formula a ha (lookupId _)).sep] with M s e he x hx
  have k := s _ he _ hx
  simp only [List.ofFn_cons] at k
  exact ⟨_,k,fun _ _ => mem_sep⟩

theorem replace_eval (a : Formula) (ha : a.Scoped (n+2)) :
    ∀ᶠ M in finiteZFC, ∀ (e : Env n), In M e →
    Replacement M (fun x y => a.eval M (y :: x :: List.ofFn e)) := by
  filter_upwards [(formula a ha (lookupId _)).image] with M s e he
  simpa only [List.ofFn_cons] using s e he

end Represented
end IU1083.FO
