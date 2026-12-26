import IU1636BorelDecoder

/-! Decode locally defined operations on mixed ordinal points. The
witnesses are total maps on names, respecting equality locally, and
work for every input, including inputs typed only on a subcondition.
The result factors the operation. It imposes no linearity requirement
on its labels. -/
noncomputable section
namespace IU.Model1636.Hosts
open Steps Cardinal IU1631 IU1632 IU1633 IU1633.Names IU1645 EastonBV EastonBV.Name
open RealCount
variable {A I : Type} [CompleteBooleanAlgebra A]
variable {p : A} {x y : Val A lam}

theorem paste_congr (g : V → RealName A) (h : p ≤ x.agree y) :
    Agree p (paste g x) (paste g y) := by
  intro n
  have hp : (⨆ i, p ⊓ (x.piece i ⊓ y.piece i)) = p := by
    rw [← inf_iSup_eq]
    exact inf_eq_left.mpr h
  rw [← hp,iSup_inf_eq,iSup_inf_eq]
  exact iSup_congr fun i => (paste_at g x i (inf_le_right.trans inf_le_left) n).trans
    (paste_at g y i (inf_le_right.trans inf_le_right) n).symm

theorem paste_reflect {r : V → RealName A} (hr : Bijection r)
    (h : Agree p (paste r x) (paste r y)) : p ≤ x.agree y := by
  refine TG.casesName (Equiv.refl V) p x fun q hq i hi =>
    TG.casesName (Equiv.refl V) q y fun b hb j hj => ?_
  by_cases e : i = j
  · subst j
    exact TG.At.eq (hi.mono hb) hj
  have he : Agree b (r i) (r j) := fun n =>
    (paste_at r x i (hb.trans hi.piece) n).symm.trans
      (((restrictAgree h (hb.trans hq)) n).trans (paste_at r y j hj.piece n))
  exact (hr.1 i j e b he).le.trans bot_le

def Factor (F : Operation A I) (r : V → RealName A) (p : A)
    (dom : A → (I → Val A lam) → Prop) (op : (I → Val A lam) → Val A lam) : Prop :=
  ∃ g : I → Val A lam → RealName A,
    (∀ i q x y, q ≤ x.agree y → Agree q (g i x) (g i y)) ∧
    ∀ q ≤ p, ∀ x, dom q x →
      Agree q (realOfColor r (op x)) (F.run (fun i => g i (x i)))

variable (F : Operation A I)

theorem bits_named (m : ℕ) :
    ∃ D : Name A, sub D (space A I) = ⊤ ∧ Borel (test (I := I) D) ∧
      (∀ x : I → RealName A, test D x = F.run x m) ∧
      universalTruth (X := fun _ => V) (fun i (x : I → V) => x i) D = ⊤ := by
  obtain ⟨D,hD,he⟩ := (test_iff (fun x => F.run x m)).mp
    (fun q x y h => F.congr q x y h m)
  refine ⟨D,hD,he.symm ▸ F.borel m,congrFun he, (truth_iff _ D).mp ?_⟩
  intro a
  obtain ⟨g,hg⟩ := F.all (fun x _ => a x)
  exact ⟨g,fun x => (congrFun (hg x) m).trans (congrFun he _).symm⟩

theorem partial_factor [Finite I] (r : V → RealName A) (p : A)
    (dom : A → (I → Val A lam) → Prop) (op : (I → Val A lam) → Val A lam)
    (mono : ∀ q b, b ≤ q → ∀ x, dom q x → dom b x)
    (ext : ∀ q ≤ p, ∀ x y, dom q x → (∀ i, q ≤ (x i).agree (y i)) →
      q ≤ (op x).agree (op y)) : Factor F r p dom op := by
  let : Nonempty V := Cardinal.mk_ne_zero_iff.mp
    ((mk_ord_toType lam).trans_ne (ne_of_gt (aleph0_pos.trans uncountable_lam)))
  let a : V ≃ Color lam := Equiv.refl V
  obtain ⟨l,hl⟩ := F.all (fun u => realOfColor r (op (fun i => TG.point a (u i))))
  refine ⟨fun i => paste (l i),fun i _ _ _ h => paste_congr _ h,?_⟩
  intro q hq x hx
  apply below.mp
  refine TG.casesTuple a q x fun b hb u hu => below.mpr ?_
  have h₁ := paste_congr r (ext b (hb.trans hq) x _ (mono q b hb x hx) (fun i => hu i))
  have h₂ := F.congr b (fun i => paste (l i) (x i)) (fun i => l i (u i))
    (fun i => paste_at (l i) (x i) (u i) (hu i).piece)
  exact fun n => (h₁ n).trans ((congrArg (fun w : RealName A => b ⊓ w n)
    (hl u)).trans (h₂ n).symm)

theorem tensor_factor [Finite I] (r : V → RealName A) (T : TensorName A I lam)
    (ht : T.Laws p) : Factor F r p T.typed T.op := by
  refine partial_factor F r p T.typed T.op (fun _ _ h _ hx i => h.trans (hx i)) ?_
  intro q hq x y hx h
  exact ht.congr q hq x y hx (fun i => (ht.inputs i).1.ext q hq _ _ (hx i) (h i)) h

theorem group_factor (G : Operation A (Fin 2)) (r : V → RealName A)
    (M : GroupName A lam) (hm : M.Laws p) :
    Factor G r p (fun q x => M.has q (x 0) ∧ M.has q (x 1)) (fun x => M.mul (x 0) (x 1)) :=
  partial_factor G r p _ _ (fun _ _ h _ hx => ⟨h.trans hx.1,h.trans hx.2⟩)
    (fun q hq _ _ hx h => hm.mul_congr q hq _ _ _ _ hx.1 hx.2 (h 0) (h 1))

theorem all_weak [Finite I] {r : V → RealName A} (hr : Bijection r) :
    ∃ H : WeakHost A I lam, (∀ x, realOfColor r (H.run x) =
      F.run (fun i => realOfColor r (x i))) ∧
      ∀ t : (I → V) → Val A lam, ∃ g : Lab A I lam lam,
        ∀ u : I → V, H.run (fun i => g i (u i)) = t u := by
  have back (z : RealName A) : realOfColor r (reindex r hr z) = z := by
    funext n
    refine by_cases_index (reindex r hr z) fun i => ?_
    exact (realOfColor_at r _ i le_rfl n).trans
      ((below.mp (show (reindex r hr z).piece i ≤ coincide z (r i) from le_rfl)) n).symm
  let run (x : I → Val A lam) := reindex r hr (F.run (fun i => realOfColor r (x i)))
  have he (x) : realOfColor r (run x) = F.run (fun i => realOfColor r (x i)) := back _
  have hc (q : A) (x y : I → Val A lam) (h : ∀ i, q ≤ (x i).agree (y i)) :
      q ≤ (run x).agree (run y) := by
    apply paste_reflect hr
    change Agree q (realOfColor r (run x)) (realOfColor r (run y))
    rw [he,he]
    exact F.congr q _ _ (fun i => paste_congr _ (h i))
  refine ⟨⟨run,hc⟩,he,fun t => ?_⟩
  obtain ⟨g,hg⟩ := F.all (fun u => realOfColor r (t u))
  refine ⟨fun i v => reindex r hr (g i v),fun u => realOfColor_injective hr.1 ?_⟩
  change realOfColor r (run _) = _
  rw [he,hg u]
  exact congrArg F.run (funext fun i => back _)

end IU.Model1636.Hosts
