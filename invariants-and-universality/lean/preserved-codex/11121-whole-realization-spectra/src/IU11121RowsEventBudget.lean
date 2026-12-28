import IU11121RowsClopenError
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

theorem after_injection (std : StandardApp V) (small : V.AtMost A V.omega) (M : Iℕ V) :
    ∃ f, V.Map f A V.omega ∧ V.InjOn f A ∧ ∀ a, V.mem a A → ¬V.mem (V.app f a) M.val := by
  obtain ⟨g,mg,ig⟩ := small
  obtain ⟨s,ms,is,eq⟩ := shift_stream std M
  obtain ⟨f,mf,read⟩ := IU11122.compose_internal mg ms
  refine ⟨f,mf,?_,?_⟩
  · intro a b ma mb e
    rw [read a ma,read b mb] at e
    exact ig _ _ ma mb (is _ _ (mg.2 _ ma).1 (mg.2 _ mb).1 e)
  intro a ma
  let n : Iℕ V := ⟨_,(mg.2 _ ma).1⟩
  rw [read a ma]
  change ¬ V.mem (V.app s n.val) M.val
  rw [eq n]
  exact fun m => (ProductSpace.N.lt.mpr m).not_ge (le_add_of_nonneg_left (ProductSpace.N.nonneg n))

theorem event_budget (std : StandardApp V)
    (P : Data V J Z b c g μ) (sm : V.AtMost A V.omega) (sub : V.sub A b)
    (dy : IU11122.Dyadic V d) (M : Iℕ V) :
    ∃ f, V.Map f V.omega b ∧ IU11122.Budgeted V μ d f ∧
      (∀ i, V.mem i M.val → V.app f i = V.empty) ∧
      ∀ a, V.mem a A → ∃ i D, V.mem i V.omega ∧ V.mem D c ∧ SameEventOff V a D (V.app f i) := by
  obtain ⟨h,mh,inj,no⟩ := after_injection std sm M
  obtain ⟨R,r⟩ := V.relate V.omega b (push h (push c (push μ (push d (V.env M.val)))))
    (fun z => (V.mem (z 0) (z 6) → z 1 = V.empty) ∧
      IU11122.Small V (z 4) (z 1) (V.app (z 5) (V.succ (z 0))) ∧
      ∀ a, V.atPair (z 2) a (z 0) → ∃ D, V.mem D (z 3) ∧ SameEventOff V a D (z 1))
    (by unfold IU11122.Small SameEventOff;solveTree11121 std)
  have zero (n) : IU11122.Small V μ V.empty n := by
    unfold IU11122.Small
    rw [P.empty]
    exact V.laws.empty_spec _
  obtain ⟨f,mf,ev⟩ := select r (by
    intro i mi
    by_cases h' : ∃ a, V.atPair h a i
    · obtain ⟨a,e⟩ := h'
      have ma := (pair_domain mh e).1
      obtain rfl := map_at mh e
      obtain ⟨D,E,md,me,s,m⟩ := small_field_error P (sub _ ma)
        (dy.pos ⟨_,V.laws.infinity.1.2 _ mi⟩)
      refine ⟨E,me,fun l => (no _ ma l).elim,m,?_⟩
      intro y k
      have eq := inj _ _ (pair_domain mh k).1 ma (map_at mh k)
      subst y
      exact ⟨D,md,s⟩
    exact ⟨V.empty,event_empty P.alg,fun _ => rfl,zero _,fun a m => (h' ⟨a,m⟩).elim⟩)
  refine ⟨f,mf,fun _ m => (ev _ m).2.1,
    fun _ m => (ev _ (V.omega_ord.1 _ M.num _ m)).1 m,?_⟩
  intro a ma
  obtain ⟨i,v⟩ := mh.2 _ ma
  obtain ⟨D,md,s⟩ := (ev _ i).2.2 a v
  exact ⟨_,D,i,md,s⟩

end
end IU11121.Spectra.FreshRows
