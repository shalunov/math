import IU1636Guest

/-! The nine-slot associative construction assembled simultaneously
over the Stone space of the final forcing algebra. -/
noncomputable section
namespace IU.Model1636.Hosts.Semi
open Steps Cardinal IU1632 IU1645 IU.Root.Ch17.JointGroups Boundary
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {p : A} {E : Theory A}
def tableAt (L : Ladder) (s : N → A) (U : Ultra A) : V → V → Bool :=
  intervalBitTable (tag L) L.ladder (fun ξ => decide (U.holds (s ξ)))

structure Realization (p : A) (E : Theory A) (L : Ladder) (s : N → A) where
  X : Type
  inst : SemigroupWithZero X
  C : letI := inst; Bank A X
  t : V → Fin 9 → Ultra A → X
  covered : letI := inst; ∀ i j, C.covered (t i j)
  read : letI := inst; ∀ b, C.v.run {U | U.holds b} = b
  model : letI := inst; C.object.Models p E (C.encode 0)
  realizes : letI := inst; ∀ U, IntervalRealizes assocPhi assocPsi (tableAt L s U)
    (fun i j => t i j U)

attribute [instance] Realization.inst

theorem of_fibres (Y : ∀ U : Ultra A, Fibre p E U) (L : Ladder) (s : N → A) :
    Nonempty (Realization p E L s) := by
  let J := Ultra A
  let D (U : J) := Run (tableAt L s U)
  let X := ∀ U : J, D U → (Y U).X
  choose a ha using fun U : J => assoc_realize (tableAt L s U) (Y U).a (Y U).b (Y U).c (Y U).nz
  let u (i : V) (j : Fin 9) : X := fun U => a U i j
  have hs : #(insert 0 (tupleEntries u) : Set X) ≤ lam :=
    mk_insert_le.trans ((add_le_add (tupleEntries_card regular_lam.1 u)
      (one_le_aleph0.trans regular_lam.1)).trans_eq (Cardinal.add_eq_self regular_lam.1))
  obtain ⟨R,hr,hm,hR⟩ := generated_binary_card (· * ·) regular_lam.1 hs
  have hz := hr (Set.mem_insert 0 _)
  let : Nonempty ↥R := ⟨⟨_,hz⟩⟩
  obtain ⟨g,hg⟩ := IU1635.list_of_bound hR
  obtain ⟨e,he⟩ := Eval.stone A
  let cut (U : J) (x : X) : X := fun W => if W = U then x W else 0
  let c : Palette A J X lam := {
    v := e
    pt := id
    read := he
    rep := fun i U => cut U (g i).val
    base := (Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType lam).trans_ne (ne_of_gt (aleph0_pos.trans uncountable_lam)))).some }
  have rep {x : X} (hx : x ∈ R) : ∃ i, (fun U => cut U x) = c.rep i := by
    obtain ⟨i,hi⟩ := hg ⟨x,hx⟩
    exact ⟨i,funext fun U => congrArg (cut U) (congrArg Subtype.val hi.symm)⟩
  have hc : c.covered 0 := by
    obtain ⟨i,hi⟩ := rep hz
    have h0 : (fun U : J => cut U 0) = 0 := by
      funext U W
      change (if W = U then (0 : D W → (Y W).X) else 0) = 0
      simp
    rw [← h0,hi]
    exact c.hasRep _
  have hmul (i j : V) : ∃ k, c.rep i * c.rep j = c.rep k := by
    obtain ⟨k,hk⟩ := rep (hm _ (g i).property _ (g j).property)
    refine ⟨k,?_⟩
    rw [← hk]
    funext U W
    change cut U (g i).val W * cut U (g j).val W = cut U ((g i).val * (g j).val) W
    by_cases hw : W = U
    · simp only [cut,ite_eq_left hw]; rfl
    · simp [cut,hw]
  let C : Bank A X := ⟨c,hc,hmul⟩
  let t (i : V) (j : Fin 9) (U : J) := cut U (u i j)
  have hcov (i : V) (j : Fin 9) : C.covered (t i j) := by
    obtain ⟨k,hk⟩ := rep (hr (Set.mem_insert_of_mem _ ⟨(i,j),rfl⟩))
    change c.covered (fun U => cut U (u i j))
    rw [hk]
    exact c.hasRep k
  refine ⟨⟨X,inferInstance,C,t,hcov,he,C.models he ?_,?_⟩⟩
  · intro U w hw v
    let b (i : ℕ) := C.decode (v i) U
    funext W r
    have atW (m : Word) : m.eval b W r = m.eval (fun i => b i W r) :=
      Word.map_eval (fun x : X => x W r) rfl (fun _ _ => rfl) b m
    refine (atW _).trans (Eq.trans ?_ (atW _).symm)
    by_cases hWU : W = U
    · exact (Y W).models w (hWU.symm ▸ hw) _
    · have hz' (i : ℕ) : b i W r = 0 := by
        let : Nonempty V := ⟨C.base⟩
        change cut U (g (C.pick (v i) U)).val W r = 0
        simp [cut,hWU]
      have van (m : Word) : m.eval (fun i => b i W r) = 0 := by
        induction m with
        | zero => rfl
        | var i => exact hz' i
        | mul x y h₁ _ => rw [Word.eval,h₁,zero_mul]
      exact (van _).trans (van _).symm
  · intro U
    let f : (D U → (Y U).X) → X := fun x W =>
      if h : W = U then h.symm ▸ x else 0
    have atU (x) : f x U = x := by simp [f]
    have hinj : Function.Injective f := fun x y h =>
      (atU x).symm.trans ((congrFun h U).trans (atU y))
    have hprod (x y) : f (x * y) = f x * f y := by
      funext W
      change f (x*y) W = f x W * f y W
      by_cases hW : W = U
      · subst W; simp [atU]
      · simp [f,hW]
    have ht : (fun i j => t i j U) = fun i j => f (a U i j) := by
      funext i j W
      by_cases hW : W = U
      · subst W
        simp [t,cut,u,atU]
      · simp [t,cut,f,hW]
    rw [ht]
    exact assoc_map (ha U) ⟨f,hinj⟩ hprod

theorem realize (hp : ⊥ < p) (h : Counter E p) (L : Ladder) (s : N → A) :
    Nonempty (Realization p E L s) :=
  of_fibres (Classical.choice (fibres h hp)) L s

end IU.Model1636.Hosts.Semi
