import IU8101PTrials
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ ν θ τ U Z I : M.obj}

def Uses (M : Model.{u}) (X U : M.obj) (n : N M) :=
  ∀ x y, M.mem x (Part M X M.omega) → M.mem y (Part M X M.omega) →
    (∀ i : N M, i < n → read M x i.v = read M y i.v) → (M.mem x U ↔ M.mem y U)

def Mutual (M : Model.{u}) (X Dm ν τ : M.obj) (n : N M) :=
  ∀ U, Event (piChart M X Dm M.omega) U → Uses M X U n →
    (read M ν U = M.empty ↔ read M τ U = M.empty)

theorem mutualD (X Dm ν τ : M.obj) {i : Γ → N M} (n : Num A i) :
    D A (fun z => Mutual M X Dm ν τ (i z)) := by
  apply D.all
  apply D.imp (eventD _ _ _ (V.last _))
  apply D.imp
  · unfold Uses
    fo
  exact (((V.const _).rd (V.last _)).eq (V.const _)).iff (((V.const _).rd (V.last _)).eq (V.const _))

theorem mutual_prefix (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (t : Supplied M X Dm θ) (l : ProductLaw M X Dm θ M.omega τ)
    (r : EquivalentRows M X Dm μ θ) (n : N M) : Mutual M X Dm ν τ n := by
  apply D.ind (r:=Mutual M X Dm ν τ) (mutualD _ _ _ _ (Num.norm (V.root M))) _ _ n
  · intro W w y
    by_cases b : ∃ x, M.mem x W
    · obtain ⟨x,hx⟩ := b
      have eq := M.ext W (Part M X M.omega) fun u => ⟨w.1 _,fun h =>
        (y x u (w.1 _ hx) h (fun i e => (lt0 i e).elim)).mp hx⟩
      have e : read M ν (Part M X M.omega) = CutOne M := m.1.one
      have f : read M τ (Part M X M.omega) = CutOne M := l.1.one
      rw [eq,e,f]
    have eq := M.ext W M.empty fun x => iff_of_false (fun h => b ⟨x,h⟩) (M.empty_spec _)
    rw [eq,m.1.empty,l.1.empty]
  intro i ih W w y
  have a := others_split i
  have h := product_law ad p s a.1
  have b := product_law ad p s (tail_sub a)
  have h' := product_law ad p t a.1
  have b' := product_law ad p t (tail_sub a)
  let H := fun α => positiveHeads M X (others i) (single i) (arrayLaw M X Dm C α (single i)) W
  have d := (section_law_graph p a b.1 w).2
  have d' := (section_law_graph p a b'.1 w).2
  have e : H μ = H θ := by
    apply M.ext
    intro x
    unfold H
    rw [d.2,d'.2]
    apply and_congr_right
    intro hx
    have q := section_event p a w hx
    rw [positive_iff,positive_iff,single_value ad p s m i h b q,single_value ad p t l i h' b' q]
    exact not_congr (r i _ (single_event i q))
  have v : Uses M X (cylinder M X (others i) (H μ)) i := by
    intro x z hx hz g
    have u := rest_mem a.1 hx
    have f := rest_mem a.1 hz
    unfold H
    rw [cylinder,back_spec (rest_internal _ _),back_spec (rest_internal _ _),
      and_iff_right hx,and_iff_right hz,d.2,d.2,and_iff_right u,and_iff_right f]
    have q : sectionAt M X (others i) (single i) W (rest M (others i) x) =
        sectionAt M X (others i) (single i) W (rest M (others i) z) := by
      apply M.ext
      intro k
      rw [section_spec,section_spec]
      apply and_congr_right
      intro hk
      apply y _ _ (join_product a u hk).1 (join_product a f hk).1
      intro j j'
      rw [(patch_spec _ _ _ _).2 _ j.ok,(patch_spec _ _ _ _).2 _ j.ok]
      split
      · rename_i q
        rw [(rest_spec _ _ _).2 _ q,(rest_spec _ _ _).2 _ q]
        exact g j ((ltS.mp j').resolve_left (fun o => ((others_spec _ _).mp q).2 (congrArg N.v o)))
      rfl
    rw [q]
  have k := ih _ (cylinder_event a.1 d.1) v
  change read M ν (cylinder M X (others i) (H μ)) = M.empty ↔ read M τ (cylinder M X (others i) (H μ)) = M.empty at k
  have u := fubini_positive ad p s a m h b w
  have v' := fubini_positive ad p t a l h' b' w
  unfold Detects at u v'
  rw [cylinder_value p s a m h b d.1,e,cylinder_value p t a l h' b' d'.1] at k
  apply not_iff_not.mp
  change read M ν W ≠ M.empty ↔ read M τ W ≠ M.empty
  rw [←positive_iff,←positive_iff,u,v',positive_iff,positive_iff]
  exact not_congr k

theorem finite_equivalence (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (t : Supplied M X Dm θ) (l : ProductLaw M X Dm θ M.omega τ)
    (r : EquivalentRows M X Dm μ θ) (n : N M)
    (b : Event (piChart M X Dm (initial M n.v)) U) :
    read M ν (cylinder M X (initial M n.v) U) = M.empty ↔
    read M τ (cylinder M X (initial M n.v) U) = M.empty := by
  apply mutual_prefix ad p s m t l r n _ (cylinder_event (prefix_sub n) b)
  intro x y hx hy g
  have e : rest M (initial M n.v) x = rest M (initial M n.v) y := by
    apply On.ext (rest_spec _ _ _).1 (rest_spec _ _ _).1
    intro i hi
    rw [(rest_spec _ _ _).2 _ hi,(rest_spec _ _ _).2 _ hi]
    exact g ⟨i,prefix_sub n _ hi⟩ ((lt_prefix _ _).mp hi)
  rw [cylinder,back_spec (rest_internal _ _),back_spec (rest_internal _ _),and_iff_right hx,and_iff_right hy,e]

end IU8101.FO.Probability
