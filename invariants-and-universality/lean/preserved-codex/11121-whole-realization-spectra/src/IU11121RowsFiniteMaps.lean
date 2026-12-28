import IU11121RowsBaseChange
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

theorem BaseChange.app (h : BaseChange V W ι) (mf : V.Map f a b) (mx : V.mem x a) :
    W.app (ι f) (ι x) = ι (V.app f x) := by
  apply W.laws.application _ _ _ ((h.edge _ _ _).mpr (mf.2 _ mx).2)
  intro y e
  obtain ⟨t,mt,et⟩ := (h.members _ _).mp e
  obtain ⟨u,mu,rfl⟩ := mf.1 _ mt
  rw [h.ordered] at et
  obtain ⟨eq,eq'⟩ := ordered_inj (M:=W) et
  obtain rfl := h.inject eq
  exact eq'.symm

theorem BaseChange.map (h : BaseChange V W ι) (mf : V.Map f a b) :
    W.Map (ι f) (ι a) (ι b) := by
  constructor
  · intro z mz
    obtain ⟨t,mt,rfl⟩ := (h.members _ _).mp mz
    obtain ⟨i,mi,rfl⟩ := mf.1 _ mt
    exact ⟨_,(h.mem _ _).mpr mi,by rw [h.app mf mi,h.ordered]⟩
  intro z mz
  obtain ⟨i,mi,rfl⟩ := (h.members _ _).mp mz
  rw [h.app mf mi,h.mem,h.edge]
  exact mf.2 _ mi

theorem BaseChange.down_map (h : BaseChange V W ι) (mf : W.Map (ι f) (ι a) (ι b)) :
    V.Map f a b := by
  have step (x) (mx : V.mem x a) : W.app (ι f) (ι x) = ι (V.app f x) ∧
      V.mem (V.app f x) b ∧ V.atPair f x (V.app f x) := by
    obtain ⟨m,t⟩ := mf.2 _ ((h.mem _ _).mpr mx)
    obtain ⟨y,my,e⟩ := (h.members _ _).mp m
    rw [← e,h.edge] at t
    have ey := V.laws.application _ _ _ t (fun z tz => h.inject
      ((map_at mf ((h.edge _ _ _).mpr tz)).symm.trans e.symm))
    rw [ey]
    exact ⟨e.symm,my,t⟩
  refine ⟨?_,fun _ m => (step _ m).2⟩
  intro z mz
  obtain ⟨t,mt,eq⟩ := mf.1 _ ((h.mem _ _).mpr mz)
  obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp mt
  rw [(step x mx).1,← h.ordered] at eq
  exact ⟨_,mx,h.inject eq⟩

theorem BaseChange.prod (h : BaseChange V W ι) (pr : V.Product a b p) :
    W.Product (ι a) (ι b) (ι p) := by
  intro z
  rw [h.members]
  constructor
  · rintro ⟨t,mt,rfl⟩
    obtain ⟨x,y,mx,my,rfl⟩ := (pr _).mp mt
    exact ⟨_,_,(h.mem _ _).mpr mx,(h.mem _ _).mpr my,h.ordered _ _⟩
  rintro ⟨x,y,mx,my,rfl⟩
  obtain ⟨s,ms,rfl⟩ := (h.members _ _).mp mx
  obtain ⟨t,mt,rfl⟩ := (h.members _ _).mp my
  exact ⟨_,(pr _).mpr ⟨_,_,ms,mt,rfl⟩,h.ordered _ _⟩

theorem BaseChange.finite_sub (h : BaseChange V W ι) {u : W.obj}
    (sub : W.sub u (ι A)) (fin : FiniteSet W u) : ∃ v, V.sub v A ∧ ι v = u := by
  have image : W.mem u (ι (V.power A)) := by
    apply finite_induction _ _ _ ⟨sub,fin⟩
    · rw [← h.empty,h.mem]
      exact (V.laws.power_spec _ _).mpr (fun _ m => (V.laws.empty_spec _ m).elim)
    intro t i _ mi _ mt
    obtain ⟨x,mx,rfl⟩ := (h.members _ _).mp mt
    obtain ⟨y,my,rfl⟩ := (h.members _ _).mp mi
    rw [← h.adjoin,h.mem]
    apply (V.laws.power_spec _ _).mpr
    intro j mj
    rcases (V.adjoin_iff _ _ _).mp mj with m|rfl
    · exact (V.laws.power_spec _ _).mp mx _ m
    exact my
  obtain ⟨v,mv,eq⟩ := (h.members _ _).mp image
  exact ⟨v,(V.laws.power_spec _ _).mp mv,eq⟩

theorem BaseChange.finite_map (h : BaseChange V W ι) {t : W.obj}
    (ma : FiniteSet W (ι a)) (mt : W.Map t (ι a) (ι b)) :
    ∃ f, V.Map f a b ∧ ι f = t := by
  obtain ⟨p,pr⟩ := V.cartesian a b
  have sub : W.sub t (ι p) := by
    intro z mz
    obtain ⟨x,mx,rfl⟩ := mt.1 _ mz
    exact (h.prod pr _).mpr ⟨_,_,mx,(mt.2 _ mx).1,rfl⟩
  obtain ⟨f,_,rfl⟩ := h.finite_sub sub (IU11122.finite_graph ma mt)
  exact ⟨_,h.down_map mt,rfl⟩

end
end IU11121.Spectra.FreshRows
