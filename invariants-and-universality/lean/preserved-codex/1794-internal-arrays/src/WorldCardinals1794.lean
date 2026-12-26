import WorldFamilies1794

/-! The comparison and continuum assertions with quantification over
ordinary internal sets and their graphs, independent of external sizes. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable {a b f : Name B}

def AtMost (c : PairClosed M B) (a j : World G) : Prop :=
  ∃ f : World G,
    (∀ i : World G, Belongs i j → ∀ x : World G, Belongs x a →
      ∀ y : World G, Belongs y a → Edge c f i x ∧ Edge c f i y → x = y) ∧
    ∀ x : World G, Belongs x a → ∃ i : World G, Belongs i j ∧ Edge c f i x

theorem atMost_iff (c : PairClosed M B) (ha : Own M a) (hb : Own M b) :
    AtMost c (value G a ha) (value G b hb) ↔ Small G a b := by
  constructor
  · rintro ⟨w,h,k⟩
    induction w using Quotient.inductionOn with
    | _ r =>
      refine ⟨_,r.property,fun i hi he x hx hu y hy hv p =>
        value_eq.mp (h (value G _ hi) he (value G _ hx) hu (value G _ hy) hv p),?_⟩
      intro x hx hu
      obtain ⟨i,hi,hv⟩ := k (value G _ hx) hu
      induction i using Quotient.inductionOn with
      | _ t => exact ⟨_,t.property,hi,hv⟩
  · rintro ⟨F,hf,h,k⟩
    refine ⟨value G _ hf,?_,fun x => Quotient.inductionOn x ?_⟩
    · intro i
      refine Quotient.inductionOn i ?_
      rintro ⟨j,hj⟩ he x
      refine Quotient.inductionOn x ?_
      rintro ⟨u,hu⟩ hr y
      refine Quotient.inductionOn y ?_
      rintro ⟨v,hv⟩ ht p
      exact value_eq.mpr (h j hj he u hu hr v hv ht p)
    · rintro ⟨u,hu⟩ hv
      obtain ⟨i,hi,hr,he⟩ := k u hu hv
      exact ⟨value G _ hi,hr,he⟩

def InitialIn (c : PairClosed M B) (a : World G) :=
  ∀ i : World G, Belongs i a → ¬AtMost c a i

theorem initialIn (c : PairClosed M B) (ho : Own M (ord B κ)) (h : Initial G κ) :
    InitialIn c (value G _ ho) := by
  intro i
  refine Quotient.inductionOn i ?_
  rintro ⟨j,hj⟩ he hs
  exact h ⟨j,hj,he,(atMost_iff c ho hj).mp hs⟩

def Equinumerous (c : PairClosed M B) (a b : World G) : Prop :=
  ∃ f : World G, FunctionOn c a b f ∧
    ∀ y : World G, Belongs y b → ∃! x : World G, Edge c f x y

theorem ordinal_mem (G : Generic M B) (i : Color κ) : In G (checked B i) (ord B κ) :=
  G.mono (checkedRoster_mem_at _ _).ge G.top

theorem ordinal_inj {i j : Color κ} (h : Same G (checked B i) (checked B j)) : i = j := by
  by_contra ne
  exact G.bot (G.mono (IU1631.distinct ne).le h)

theorem equinumerous_iff (l : Laws G) (r : Roster G κ) (ho : Own M (ord B κ))
    (hb : Own M b) : Equinumerous l.pairs (value G _ ho) (value G _ hb) ↔ InternalSize G b κ := by
  constructor
  · rintro ⟨w,hw,hs⟩
    induction w using Quotient.inductionOn with
    | _ v =>
      refine ⟨_,v.property,?_,?_,?_,?_⟩
      · intro i hi
        obtain ⟨y,hy,he⟩ := (hw.2 (value G _ (r.1 _ hi)) (ordinal_mem G i)).1
        induction y using Quotient.inductionOn with
        | _ z => exact ⟨_,z.property,hy,he⟩
      · rintro i hi x y ⟨hx,_,he⟩ ⟨hy,_,he'⟩
        exact value_eq.mp ((hw.2 (value G _ (r.1 _ hi)) (ordinal_mem G i)).2
          (value G _ hx) (value G _ hy) he he')
      · rintro i hi j hj x y ⟨hx,hb',he⟩ ⟨_,_,he'⟩ eq
        have hu := hs (value G _ hx) hb'
        exact ordinal_inj (value_eq.mp
          (hu.unique (y₁ := value G _ (r.1 _ hi)) (y₂ := value G _ (r.1 _ hj)) he
            (edge_move he' (same_refl _) (Same.symm eq))))
      · intro y hy h
        obtain ⟨x,he,_⟩ := hs (value G _ hy) h
        have ht := (edge_parts hw he).1
        induction x using Quotient.inductionOn with
        | _ u =>
          obtain ⟨i,hi⟩ := (r.2 _ u.property).mp ht
          exact ⟨_,i.property,hy,h,edge_move he hi (same_refl _)⟩
  · rintro ⟨F,hf,ht,hu,hin,hc⟩
    let f := restrictGraph (ord B κ) b F
    have hf' := ((l.funs _ ho _ hb).2 _ hf).1
    have hsub : SubsetIn G f (product (ord B κ) b) := fun _ _ h => (restricted.mp h).1
    have hmap : Maps G (ord B κ) b f := by
      intro x hx he
      obtain ⟨i,hi⟩ := (r.2 _ hx).mp he
      obtain ⟨y,hy,hyb,hyf⟩ := ht _ i.property
      refine ⟨⟨y,hy,hyb,restricted.mpr ⟨pair_product.mpr ⟨he,hyb⟩,
        edge_move hyf (Same.symm hi) (same_refl _)⟩⟩,fun a ha z hz e => ?_⟩
      obtain ⟨h₁,h₂⟩ := restricted.mp e.1
      obtain ⟨h₃,h₄⟩ := restricted.mp e.2
      exact hu _ i.property a z ⟨ha,(pair_product.mp h₁).2,edge_move h₂ hi (same_refl _)⟩
        ⟨hz,(pair_product.mp h₃).2,edge_move h₄ hi (same_refl _)⟩
    have ff := (l.spaceOf ho hb (value G _ hf')).mp
      ((((l.funs _ ho _ hb).2 _ hf').2).mpr ⟨hsub,hmap⟩)
    refine ⟨_,ff,fun y => Quotient.inductionOn y ?_⟩
    rintro ⟨z,hz⟩ hzb
    obtain ⟨i,hi,_,_,he⟩ := hc z hz hzb
    refine ⟨value G _ (r.1 _ hi),restricted.mpr ⟨pair_product.mpr
      ⟨ordinal_mem G i,hzb⟩,he⟩,fun x => Quotient.inductionOn x ?_⟩
    rintro ⟨w,hw⟩ h'
    obtain ⟨j,hj⟩ := (r.2 w hw).mp (edge_parts ff h').1
    have e := hin j.val j.property i hi z z
      ⟨hz,hzb,edge_move (restricted.mp h').2 hj (same_refl _)⟩
      ⟨hz,hzb,he⟩ (same_refl _)
    exact value_eq.mpr (e ▸ hj)

end IU1794.Extension.Internal
end
