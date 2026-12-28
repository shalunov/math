import IU11121RowsFiniteMaps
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

theorem BaseChange.equinum (h : BaseChange V W ι) (eq : V.Equinum a b) : W.Equinum (ι a) (ι b) := by
  obtain ⟨f,mf,inj,onto⟩ := eq
  refine ⟨_,h.map mf,?_,?_⟩
  · intro u v mu mv e
    obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp mu
    obtain ⟨y,my,rfl⟩ := (h.members _ _).mp mv
    rw [h.app mf mx,h.app mf my] at e
    exact congrArg ι (inj _ _ mx my (h.inject e))
  intro z mz
  obtain ⟨y,my,rfl⟩ := (h.members _ _).mp mz
  obtain ⟨x,mx,e⟩ := onto y my
  exact ⟨_,(h.mem _ _).mpr mx,(h.app mf mx).trans (congrArg ι e)⟩

theorem BaseChange.finite (h : BaseChange V W ι) (fa : FiniteSet V a) : FiniteSet W (ι a) :=
  ⟨_,(h.nat _).mpr (size_spec fa).1,h.equinum (size_spec fa).2⟩

theorem BaseChange.number (h : BaseChange V W ι) (fa : FiniteSet V a) :
    (ProductSpace.number W (ι a)).val = ι (ProductSpace.number V a).val :=
  count_eq_num (h.finite fa) ((h.nat _).mpr (size_spec fa).1) (h.equinum (size_spec fa).2)

theorem BaseChange.multiply (h : BaseChange V W ι) {n m : Iℕ W}
    (a : n.val = ι α.val) (b : m.val = ι β.val) : (n*m).val = ι (α*β).val := by
  apply Eq.symm
  apply (mul_iff (A:=n) (B:=m)).mp
  obtain ⟨mc,p,pr,eq⟩ := (mul_iff (A:=α) (B:=β)).mpr rfl
  rw [a,b]
  exact ⟨(h.nat _).mpr mc,_,h.prod pr,h.equinum eq⟩

theorem BaseChange.half (h : BaseChange V W ι) (fa : FiniteSet V a) (fb : FiniteSet V b) :
    ProductSpace.number W (ι a) ≤ 2 * ProductSpace.number W (ι b) ↔
      ProductSpace.number V a ≤ 2 * ProductSpace.number V b := by
  have t : (2:Iℕ W).val = ι (2:Iℕ V).val := by rw [model_two,model_two,h.two]
  have m := h.multiply (α:=2) (β:=ProductSpace.number V b) t (h.number fb)
  rw [ProductSpace.N.sub,ProductSpace.N.sub,h.number fa,m,h.sub]

theorem BaseChange.word (h : BaseChange V W ι) (mn : V.Map N V.omega V.omega)
    (ma : V.sub a V.omega) (dx : DigitWord V N a x) : DigitWord W (ι N) (ι a) (ι x) := by
  refine ⟨by rw [← h.omega]; exact h.map dx.1,?_⟩
  intro j mj
  obtain ⟨i,mi,rfl⟩ := (h.members _ _).mp mj
  rw [h.app dx.1 mi,h.app mn (ma _ mi),h.mem]
  exact dx.2 _ mi

theorem BaseChange.word_down (h : BaseChange V W ι) (mn : V.Map N V.omega V.omega)
    (ma : V.mem a V.omega) {u : W.obj} (du : DigitWord W (ι N) (ι a) u) :
    ∃ x, DigitWord V N a x ∧ ι x = u := by
  have mu := du.1
  rw [← h.omega] at mu
  obtain ⟨x,mx,rfl⟩ := h.finite_map (h.finite (finite_num V ma)) mu
  refine ⟨x,⟨mx,?_⟩,rfl⟩
  intro i mi
  have m := du.2 _ ((h.mem _ _).mpr mi)
  rw [h.app mx mi,h.app mn (V.omega_ord.1 _ ma _ mi),h.mem] at m
  exact m

end
end IU11121.Spectra.FreshRows
