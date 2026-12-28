import ExtensionArity1636

/-! What a same-ambient-universe relative-consistency reading would
require. Preservation and the interpreted continuum bijection alone
bound the ground continuum, without assuming CH or a generic filter. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name EastonGround IU1632 IU1633 IU1633.Names
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

theorem initial_bound {X J Y : Obj U} (h : Initial X) (hj : J ∈ X) (eq : Equip J Y)
    {F : Obj U} (f : Inj F X Y) : False := by
  obtain ⟨G,s,i⟩ := eq
  obtain ⟨H,hh,e⟩ := inverse U s i
  obtain ⟨T,t,k⟩ := compose U f.1 hh
  have ti : Inj T X J := by
    refine ⟨t,fun x hx y hy j tx ty => ?_⟩
    obtain ⟨a,ha,fx⟩ := f.1.value hx
    obtain ⟨b,hb,fy⟩ := f.1.value hy
    obtain ⟨u,_,hu⟩ := hh.value ha
    obtain ⟨v,_,hv⟩ := hh.value hb
    rw [← t.unique tx (k _ _ _ fx hu)] at hu
    rw [← t.unique ty (k _ _ _ fy hv)] at hv
    rw [s.1.unique ((e ..).mpr hu) ((e ..).mpr hv)] at fx
    exact f.2 _ hx _ hy _ fx fy
  obtain ⟨a,rfl⟩ := onto U T
  obtain ⟨R,_,r⟩ := relation U J X (Q := fun j x => Edge (obj U a) x j)
    (fun j x => mem (pair x j) a) (stable_edge a) (stable_edge' a) (fun _ _ => edge_obj U ..)
  apply h J hj R
  · exact fun j _ x hx y hy he => ti.2 x hx y hy j
      ((r ..).mp he.1).2.2 ((r ..).mp he.2).2.2
  · intro x hx
    obtain ⟨j,hj',e'⟩ := t.value hx
    exact ⟨j,hj',(r ..).mpr ⟨hj',hx,e'⟩⟩

def constantReal (x : ℕ → Bool) : RealName A := fun n => if x n then ⊤ else ⊥
theorem constant_apart {x y : ℕ → Bool} (h : x ≠ y) :
    beq (real (constantReal x)) (real (constantReal y)) = (⊥ : A) := by
  obtain ⟨n,hn⟩ : ∃ n, x n ≠ y n := by_contra fun ne => h
    (funext fun n => by_contra fun e => ne ⟨n,e⟩)
  have e := (real_eq (B := A) (x := constantReal x) (y := constantReal y)).mp le_rfl n
  cases hx : x n <;> cases hy : y n <;> simp only [hx,hy] at hn
  · exact (hn rfl).elim
  · simpa only [constantReal,hx,hy,ite_true,Bool.false_eq_true,ite_false,inf_bot_eq,inf_top_eq]
      using e.symm
  · simpa only [constantReal,hx,hy,ite_true,Bool.false_eq_true,ite_false,inf_bot_eq,inf_top_eq]
      using e
  · exact (hn rfl).elim

theorem ground_reals : ∃ F, Inj F (card U continuum) (reals U) := by
  have h : #continuum.ord.ToType ≤ #(ℕ → Bool) := by
    rw [mk_ord_toType,mk_arrow,lift_id,lift_id,mk_bool,mk_nat];exact le_rfl
  obtain ⟨e⟩ := h
  let f (i : continuum.ord.ToType) : Name A := real (constantReal (e i))
  let r (i : continuum.ord.ToType) : Name A := check (ordLabel continuum.ord i)
  have l : Listing (listName f) f := ⟨fun _ => list_mem ..,fun _ _ ne =>
    constant_apart (fun he => ne (e.injective he))⟩
  refine ⟨obj U (zipName r f),?_,fun x _ y _ z hx hy => ?_⟩
  · rw [reals,naturals,basis,power_obj]
    refine zip_arr U (ordinal_list _) fun i => ?_
    rw [power_at]
    exact (subset_typed (fun j : NatIndex => constantReal (e i) j.down)).ge
  · have g := zip_arr U l (Y := oname continuum.ord) (s := r) fun i => (ordinal_list _).entry i
    exact g.unique ((zip_flip U ..).mp hx) ((zip_flip U ..).mp hy)

theorem ambient_bound (h : Arithmetic U) : Cardinal.continuum ≤ lam := by
  by_contra! he
  obtain ⟨F,f⟩ := ground_reals U
  exact initial_bound U (h.1 _ aleph0_le_continuum)
    ((ordinal_mem U).mpr (ord_strictMono he)) h.2.1 f
end IU.Model1636.Extension
