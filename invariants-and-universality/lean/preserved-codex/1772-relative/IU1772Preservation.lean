import IU1772Select
/-! Preservation above the size bound, without external cardinals. A lowering map would give a ground surjection or cofinal function on the smaller domain times the conditions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


variable {N X Y F R : ZFSet.{u}} (U : Space N)

include U in
theorem flip {X Y : ZFSet.{u}} (hx : X ∈ N) (hy : Y ∈ N) (hf : F ∈ N) :
    ∃ K ∈ N, ∀ a b, pair a b ∈ K ↔ a ∈ X ∧ b ∈ Y ∧ pair b a ∈ F := by
  have pars := (two hx hy).cons hf
  obtain ⟨K,hK,h⟩ := select U (U.prod hx hy) pars (Test.someIn U (parameter pars 1)
    (Test.someIn U (parameter pars 2).up ((Test.pairIs U Slot.new.up Slot.new input.up.up).and
      (Test.edge U Slot.new Slot.new.up (parameter pars 0).up.up))))
  refine ⟨K,hK,fun a b => ?_⟩
  rw [h,pair_mem_prod]
  constructor
  · rintro ⟨⟨ha,hb⟩,x,_,y,_,eq,e⟩
    change pair a b = pair x y at eq
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact ⟨ha,hb,e⟩
  · rintro ⟨ha,hb,e⟩
    exact ⟨⟨ha,hb⟩,a,ha,b,hb,rfl,e⟩

def Onto (X Y F : ZFSet.{u}) := IsFunc X Y F ∧ ∀ b ∈ Y, ∃ a ∈ X, pair a b ∈ F

variable (B : GroundZF M) {G : Set P.Conditions} (hG : Generic P G)
include B hG

theorem injection_cover (hx : X ∈ M) (hy : Y ∈ M) (hne : Nonvoid Y)
    (hf : F ∈ extension P G) (inj : Injects Y X F) :
    ∃ H ∈ M, Onto (prod X P.carrier) Y H := by
  have down := ground_subset_extension P (B.basic.checkFragment P) hG
  obtain ⟨K,hK,h⟩ := flip (generic_space B hG) (down hx) (down hy) hf
  have single : ∀ a b c, pair a b ∈ K → pair a c ∈ K → b = c :=
    fun a b c u v => inj.2 b c a ((h _ _).mp u).2.2 ((h _ _).mp v).2.2
  obtain ⟨H,hH,f,hit⟩ := function_cover P B hG hx hy hne hK single
  refine ⟨H,hH,f,?_⟩
  intro y hy'
  obtain ⟨x,he,_⟩ := inj.1.2 y hy'
  have hx' := (pair_mem_prod.mp (inj.1.1 he)).2
  obtain ⟨p,_,e⟩ := hit x hx' y hy' ((h x y).mpr ⟨hx',hy',he⟩)
  exact ⟨_,pair_mem_prod.mpr ⟨hx',p.property⟩,e⟩

theorem initial_preserved (hr : R ∈ M) (hi : Initial M R)
    (small : ∀ d ∈ R, ¬ ∃ H ∈ M, Onto (prod d P.carrier) R H) :
    Initial (extension P G) R := by
  refine ⟨hi.1,?_⟩
  rintro d hd ⟨F,hf,inj⟩
  exact small d hd (injection_cover P B hG (P.down hr hd) hr ⟨d,hd,rfl⟩ hf inj)

theorem cofinality_preserved {d : ZFSet.{u}} (hr : R ∈ M) (hd : d ∈ M) (hne : Nonvoid R)
    (h : Cof M R d) (small : ∀ x ∈ d, ¬ ∃ H ∈ M, Cofinal (prod x P.carrier) R H) :
    Cof (extension P G) R d := by
  obtain ⟨f,hf,cf⟩ := h.2.1
  refine ⟨h.1,⟨f,ground_subset_extension P (B.basic.checkFragment P) hG hf,cf⟩,?_⟩
  rintro x hx ⟨F,hF,k⟩
  exact small x hx (cofinal_cover P B hG (P.down hd hx) hr hne hF k)

theorem ground_initial_of_initial (hi : Initial (extension P G) R) : Initial M R := by
  refine ⟨hi.1,?_⟩
  rintro d hd ⟨F,hf,inj⟩
  exact hi.2 d hd ⟨F,ground_subset_extension P (B.basic.checkFragment P) hG hf,inj⟩

theorem cofinality_nonincrease {d e : ZFSet.{u}} (ho : OrdinalSet R)
    (hd : d ∈ R ∨ d = R) (he : e ∈ R ∨ e = R) (h : Cof M R d) (k : Cof (extension P G) R e) :
    e ∈ d ∨ e = d := by
  obtain ⟨f,hf,cf⟩ := h.2.1
  have ne : d ∉ e := fun l => k.2.2 _ l
    ⟨f,ground_subset_extension P (B.basic.checkFragment P) hG hf,cf⟩
  rcases hd with hd|rfl
  · rcases he with he|rfl
    · exact (ho.2.2 e he d hd).imp_right fun h => h.resolve_right ne
    · exact (ne hd).elim
  exact he

end MixedBV.Ground.Relative
end
