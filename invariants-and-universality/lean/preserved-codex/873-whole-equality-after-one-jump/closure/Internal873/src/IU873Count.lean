import IU873Stages
import IU873Words
/-! Count each successful canonical cylinder exactly once, using an
internal bounded loop. The number computed is the nominal IU821FO.size. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


theorem count_le_loop {P : N M → N M → Prop}
    (r : Check o (fun t => P (lo t) (hi t))) (bnd : Computes o f)
    (bound : ∀ i w, P i w → w < f i) : Computes o (fun i => count (P i)) := by
  obtain ⟨t,h,d⟩ := r
  let step := fun i j (v : N M) => if t (cp i j) = 0 then S v else v
  have u : Computes o (fun i => iter 0 (step i) (f i)) := by
    open Computes in
      exact loop (s:=step) bnd (kon _) ((h.ap (ident.left.pair ident.right.left)).ifz
        ident.right.right.succ ident.right.right)
  apply u.cong
  intro i
  have test (j) : t (cp i j) = 0 ↔ P i j := by simpa only [lo_cp,hi_cp] using d (cp i j)
  have st : Step (step i) := fun j v =>
    Num.cond (((FnV.fixed h.1).call ((Num.const i).cp j)).eq (Num.const 0)) v.s v
  have card (n : N M) : Card (fun w => P i w ∧ w < n) (iter 0 (step i) n) := by
    apply D.ind (r:=fun n => Card (fun w => P i w ∧ w < n) (iter 0 (step i) n)) _ _ _ n
    · let j := Num.norm (V.last (base M))
      let v := Num.norm (V.root M)
      have s := (((FnV.fixed h.1).call ((Num.const i).cp j)).eq (Num.const 0)).congr
        (fun _ => test _)
      exact cardD (P:=fun x w => P i w ∧ w < asN M x) (s.and (j.lt v.up))
        (Num.iter (s:=fun _ => step i) (Num.const 0) v
          (st (Num.norm (V.last _)).up (Num.norm (V.last _))))
    · rw [iter_zero _ st]
      exact Card.zero fun _ v => lt0 _ v.2
    intro j prev
    rw [iter_succ _ st,show step i j = fun v => if t (cp i j) = 0 then S v else v from rfl]
    split
    next z =>
      apply prev.insert (x:=j) (fun v => ir _ v.2)
      intro w
      rw [ltS]
      exact ⟨fun ⟨v,e⟩ => e.elim Or.inr (fun t => Or.inl ⟨v,t⟩),
        by rintro (⟨v,e⟩|rfl);exact ⟨v,.inr e⟩;exact ⟨(test _).mp z,refl _⟩⟩
    next z =>
      have q : (fun w => P i w ∧ w < S j) = (fun w => P i w ∧ w < j) := by
        funext w
        exact propext ⟨fun ⟨v,l⟩ => ⟨v,(ltS.mp l).resolve_left (fun e =>
          z ((test _).mpr (e ▸ v)))⟩,fun ⟨v,l⟩ => ⟨v,trans l (next _)⟩⟩
      rw [q];exact prev
  have eq : (fun w => P i w ∧ w < f i) = P i :=
    funext fun w => propext ⟨And.left,fun v => ⟨v,bound _ _ v⟩⟩
  have p := card (f i)
  rw [eq] at p
  exact p.value.symm

theorem mono_cp {i j k m : N M} (h : i ≤ j) (v : k ≤ m) : cp i k ≤ cp j m :=
  sum_mono (monoT (sum_mono h v)) v

def limitWord (n : N M) := S (tab n (fun _ => 1))

theorem word_bound (n : N M) (r : Real M) : Cyl r n < limitWord n := by
  let top := fun _ : N M => (1 : N M)
  have ht : Inside top := graph_exists (Num.const _)
  have q : stack (bit r) n ≤ stack top n := by
    apply D.ind (r:=fun k => stack (bit r) k ≤ stack top k) _ _ _ n
    · obtain ⟨g,e⟩ := (bitIn r).repr
      rw [e];unfold stack top;fx
    · unfold stack
      rw [iter_zero _ (s:=fun j v => cp (bit r j) v)
        (fun u v => (bitD (RV.const r) u).cp v),
        iter_zero _ (s:=fun j v => cp (top j) v) (fun _ v => (Num.const _).cp v)]
      exact refl _
    intro j t
    rw [stack_s (bitIn _),stack_s ht]
    apply mono_cp _ t
    unfold bit
    split
    · exact refl _
    exact zle _
  exact ltS.mpr (mono_cp (refl n) q)

theorem check_approx (z : Real M) (u : Computes (bit z) a) (h : Computes (bit z) b)
    (v : Computes (bit z) c) :
    Check (bit z) (fun t => slice (approx z (a t) (b t)) (b t) (c t)) := by
  have r := query_time (query_join z (r:=fun t => unword (c t)) (query_word v)
    (Computes.self (bitIn z))) u h
  have eq : Computes (bit z) (fun i => Cyl (unword (c i)) (b i)) :=
    Computes.tab (r:=fun t => bit (unword (c t))) h (query_word v)
  apply ((Check.eq v eq).and r).congr
  intro i
  refine ⟨fun t => ⟨_,t.1,t.2⟩,?_⟩
  rintro ⟨x,e,s⟩
  have l : Level (b i) (c i) := ⟨x,e⟩
  have t := cyl_unword l
  exact ⟨t.symm,approxL _ _ _ _ _ (cyl_same.mp (e.symm.trans t.symm)) s⟩

def mass (z : Real M) (e n : N M) := size (approx z e n) n

theorem mass_computable (z : Real M) (u : Computes (bit z) a) (h : Computes (bit z) b) :
    Computes (bit z) (fun i => mass z (a i) (b i)) := by
  apply count_le_loop (P:=fun t => slice (approx z (a t) (b t)) (b t))
    (f:=fun t => limitWord (b t))
  · exact check_approx _ (u.ap Computes.ident.left) (h.ap Computes.ident.left) Computes.ident.right
  · exact (Computes.tab (r:=fun _ _ => 1) h (Computes.kon 1)).succ
  · rintro _ _ ⟨x,rfl,_⟩;exact word_bound _ x

end IU873.Machine
