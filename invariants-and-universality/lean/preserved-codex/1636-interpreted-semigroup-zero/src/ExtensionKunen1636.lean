import ExtensionRectangles1636

/-! Kunen at every internal size ≤ continuum from the original tests.
The σ-algebras and their countable sequences are themselves sets. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names Steps
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A) {K M : Obj U}

theorem open_left (w : Cyl → A) (F : Name A) (b : RealName A) :
    Stable (fun x => openValue w (two (realRead F x) b)) := by
  intro x y
  refine (openValue_ext w (p := beq x y) (x := two (realRead F x) b)
    (y := two (realRead F y) b) ?_).le.trans inf_le_right
  intro k
  by_cases h : k = 0
  · simp only [two,h,ite_true];exact read_congr le_rfl
  · simp only [two,h,ite_false];exact fun _ => rfl

theorem open_right (w : Cyl → A) (a : RealName A) (G : Name A) :
    Stable (fun y => openValue w (two a (realRead G y))) := by
  intro x y
  refine (openValue_ext w (p := beq x y) (x := two a (realRead G x))
    (y := two a (realRead G y)) ?_).le.trans inf_le_right
  intro k
  by_cases h : k = 0
  · simp only [two,h,ite_true];exact fun _ => rfl
  · simp only [two,h,ite_false];exact read_congr le_rfl

theorem fsigma_good (hm : RectangleSigma K M) (w : OpenTable A) (F G : Name A) :
    Good U K M (fun x y => ⨆ n, (event w (num 0) (num n) (realRead F x) (realRead G y))ᶜ) := by
  let v (i : Name A) (c : Cyl) := mixNat (fun n => w 0 n c) i
  have h := countable_good U hm
    (d := fun i x y => (openValue (v i) (two (realRead F x) (realRead G y)))ᶜ)
    (fun _ _ => (Stable.any fun c =>
      (mix_stable (fun n => w 0 n c)).and (Stable.const _)).not)
    (fun _ _ => (open_left _ _ _).not) (fun _ _ => (open_right _ _ _).not)
    (fun _ _ => (open_good U hm _ F G).negate hm)
  have ve (n : ℕ) : v (num n) = w 0 n := funext fun _ => mix_num _ n
  simpa only [ve,event_at] using h

theorem kunen_of_graph {D : Obj U} (hD : UniversalSquare U D)
    {w : OpenTable A} (hO : BitTests D (obj U (opens w))) {J : Obj U}
    (hj : Inj J K (reals U)) : Kunen K := by
  let i := obj U (num 0)
  have hi : i ∈ naturals U := U.up (num_mem 0) U.top
  obtain ⟨B,_,hb⟩ := projection_rel U D i
  intro M hm T ht
  obtain ⟨F,G,f,g,l⟩ := represents_all U hD hi hb K J hj T ht
  obtain ⟨F,rfl⟩ := onto U F
  obtain ⟨G,rfl⟩ := onto U G
  obtain ⟨S,hs,e⟩ := fsigma_good U hm w F G
  refine HasSet.mem (K := K) ⟨S,hs,hm.subsets _ hs,fun x hx y hy => ?_⟩ ht
  obtain ⟨x,rfl⟩ := onto U x
  obtain ⟨y,rfl⟩ := onto U y
  obtain ⟨a,ha,xa⟩ := f.value hx
  obtain ⟨b,hb',yb⟩ := g.value hy
  have l' := l _ _ _ _ xa yb
  have hp : opair a b ∈ sq U := (pair_iff U ..).mpr ⟨ha,hb'⟩
  obtain ⟨z,_,hz⟩ := hD.1.value hp
  have step : Edge B a b ↔ i ∈ z := (hb _ hp).trans
    ⟨fun ⟨t,h,m⟩ => (hD.1.unique h hz) ▸ m,fun m => ⟨z,hz,m⟩⟩
  have r := (l'.trans step).trans (hO.2 a ha b hb' z hz i hi)
  rw [← read_true U f xa,← read_true U g yb] at r
  exact (e _ hx _ hy).trans ((exists_nat U (stable_j w (num 0) (realRead F x) (realRead G y)).not
    (Q := fun j => ¬Edge (obj U (opens w)) (opair i j)
      (opair (R U (realRead F x)) (R U (realRead G y))))
    (fun j => by rw [show i = obj U (num 0) from rfl,event_obj,U.neg])).symm.trans r.symm)

theorem all_kunen {L : Hosts.Ladder} {W : Name A} (h : ModelData A L W) :
    ∀ K J, Inj J K (reals U) → Kunen K := by
  obtain ⟨D,w,hD,hO,_⟩ := fsigma_graph U h.test.2.2.2.1 h.reals
  exact fun _ _ hj => kunen_of_graph U hD hO hj
end IU.Model1636.Extension
