import ExtensionGuess1636

/-! Function sets in the interpreted model. The cut is made inside
the internal powerset of a product. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

theorem Arr.ext {U : Ultra A} {G H X Y : Obj U} (h : Arr G X Y)
    (k : Arr H X Y) (s : Sub G H) : G = H := by
  refine Extension.ext U fun z => ⟨s _,fun hz => ?_⟩
  obtain ⟨x,hx,y,_,rfl⟩ := (prod_iff U ..).mp (k.1 z hz)
  obtain ⟨w,_,hw⟩ := h.value hx
  rw [k.unique (y := y) hz (s _ hw)]
  exact hw

theorem arr_iff (X Y G : Obj U) :
    Arr G X Y ↔ Sub G (product X Y) ∧ Single Y X G ∧ ∀ x ∈ X, ∃ y ∈ Y, Edge G x y := by
  refine ⟨fun h => ⟨h.1,fun _ _ _ _ _ _ e => h.unique e.1 e.2,fun _ => h.value⟩,?_⟩
  rintro ⟨h,k,t⟩
  refine ⟨h,fun x hx => ?_⟩
  obtain ⟨y,hy,e⟩ := t x hx
  exact ⟨y,⟨hy,e⟩,fun z hz => k x hx z hz.1 y hy ⟨hz.2,e⟩⟩

def funB (X Y G : Name A) := bankFunctionTruth Y X G ⊓
  (⨅ x : Name A, mem x X ⇨ ⨆ y, mem y Y ⊓ mem (pair x y) G)
theorem fun_stable (X Y : Name A) : Stable (funB X Y) := by
  unfold funB bankFunctionTruth
  exact (Stable.all fun _ => (Stable.const _).imp (Stable.all fun _ =>
    (Stable.const _).imp (Stable.all fun _ => (Stable.const _).imp
      (((Stable.has _).and (Stable.has _)).imp (Stable.const _))))).and
    (Stable.all fun _ => (Stable.const _).imp (Stable.any fun _ =>
      (Stable.const _).and (Stable.has _)))

def FunctionSet {U : Ultra A} (S X Y : Obj U) := ∀ G, G ∈ S ↔ Arr G X Y
theorem function_set (X Y : Obj U) : ∃ S, FunctionSet S X Y := by
  obtain ⟨x,rfl⟩ := onto U X
  obtain ⟨y,rfl⟩ := onto U Y
  let Q (G : Obj U) := Single (obj U y) (obj U x) G ∧
    ∀ a ∈ obj U x, ∃ b ∈ obj U y, Edge G a b
  have h (g : Name A) : Q (obj U g) ↔ U.holds (funB x y g) := by
    unfold Q funB
    rw [both,single_iff]
    refine and_congr_right fun _ => all_iff U ((Stable.inside x).imp
      (Stable.any fun _ => (Stable.const _).and (stable_edge' g _))) fun a => ?_
    rw [mem_obj,implies]
    refine imp_congr_right fun _ => ex_iff U ((Stable.inside y).and
      (stable_edge g a)) fun b => ?_
    rw [mem_obj,edge_obj,both]
  obtain ⟨S,hS⟩ := separate U (fun_stable x y)
    (power (product (obj U x) (obj U y))) h
  exact ⟨S,fun G => by rw [hS,mem_power,arr_iff]⟩

theorem equip_trans {X Y Z : Obj U} (h : Equip X Y) (k : Equip Y Z) : Equip X Z := by
  obtain ⟨F,⟨f,fs⟩,_,fi⟩ := h
  obtain ⟨G,⟨g,gs⟩,_,gi⟩ := k
  obtain ⟨a,rfl⟩ := onto U F
  obtain ⟨b,rfl⟩ := onto U G
  let Q (z : Obj U) := ∃ x y t, z = opair x t ∧ Edge (obj U a) x y ∧ Edge (obj U b) y t
  let d (z : Name A) := ⨆ x, ⨆ y, ⨆ t, beq z (pair x t) ⊓ (mem (pair x y) a ⊓ mem (pair y t) b)
  have hd : Stable d := Stable.any fun _ => Stable.any fun _ => Stable.any fun _ =>
    (Stable.eq _).and (Stable.const _)
  have he (z : Name A) : Q (obj U z) ↔ U.holds (d z) := by
    unfold Q d
    refine ex_iff U (Stable.any fun _ => Stable.any fun _ =>
      (stable_pair_l _ _).and ((stable_edge' _ _).and (Stable.const _))) fun x => ?_
    refine ex_iff U (Stable.any fun _ =>
      (Stable.const _).and ((stable_edge _ _).and (stable_edge' _ _))) fun y => ?_
    refine ex_iff U ((stable_pair_r _ _).and ((Stable.const _).and (stable_edge _ _))) fun t => ?_
    rw [both,both,opair_at,eq_obj,edge_obj,edge_obj]
  obtain ⟨H,hH⟩ := separate U hd (product X Z) he
  have edge (x z : Obj U) :
      Edge H x z ↔ ∃ y, Edge (obj U a) x y ∧ Edge (obj U b) y z := by
    rw [Edge,hH,pair_iff]
    constructor
    · rintro ⟨_,x',y,t,ht,hf,hg⟩
      obtain ⟨rfl,rfl⟩ := (opair_eq U).mp ht
      exact ⟨y,hf,hg⟩
    · rintro ⟨y,hf,hg⟩
      exact ⟨⟨(f.bounds hf).1,(g.bounds hg).2⟩,_,_,_,rfl,hf,hg⟩
  have ar : Arr H X Z := by
    refine ⟨fun z hz => ((hH z).mp hz).1,fun x hx => ?_⟩
    obtain ⟨y,hy,hf⟩ := f.value hx
    obtain ⟨z,hz,hg⟩ := g.value hy
    refine ⟨z,⟨hz,(edge ..).mpr ⟨_,hf,hg⟩⟩,fun t ht => ?_⟩
    obtain ⟨w,hw,hw'⟩ := (edge ..).mp ht.2
    rw [f.unique hw hf] at hw'
    exact g.unique hw' hg
  refine ⟨H,⟨ar,fun z hz => ?_⟩,ar,fun x hx w hw z h1 h2 => ?_⟩
  · obtain ⟨y,hy,hg⟩ := gs z hz
    obtain ⟨x,hx,hf⟩ := fs y hy
    exact ⟨x,hx,(edge ..).mpr ⟨_,hf,hg⟩⟩
  · obtain ⟨y,hf,hg⟩ := (edge ..).mp h1
    obtain ⟨v,kf,kg⟩ := (edge ..).mp h2
    rw [gi y (g.bounds hg).1 v (g.bounds kg).1 z hg kg] at hf
    exact fi x hx w hw v hf kf
end IU.Model1636.Extension
