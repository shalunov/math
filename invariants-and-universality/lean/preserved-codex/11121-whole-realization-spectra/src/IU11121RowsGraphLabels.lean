import IU11121RowsCorrectedPass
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

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

theorem all_cuts_refine (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (cuts : AllCuts V κ Φ N p r B) :
    ∃ q U, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      InternalTree.Tree V.toSets κ Φ N q U r ∧ Disjoint V.toSets U B :=
  avoiding_limit std sc tree nn (δ:=1) (β:=16) ProductSpace.N.one_pos cuts

theorem graph_positive (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets .star Φ N p T r) (nn : Norms V.toSets T p)
    {a k h : Iℕ V} (nd : Node V.toSets .star N r k.val)
    (large : 16 ≤ internalExp 2 k) (norm : MinNorm V p T (1:Iℕ V).val)
    (mass : Sustains V .star N p T r (1:Iℕ V).val (2:Iℕ V).val)
    (box : DigitBox V N a.val e f X) (ek : V.sub e k.val)
    (ka : k ≤ a) (ah : a ≤ h) (sp : Space V a.val Y) (pr : V.Product X Y J)
    (labels : HalfLabels V .star N T h.val X L) :
    ∃ H, V.sub H J ∧ number V J ≤ 8 * (number V H * internalExp 2 k) ∧
      ∀ x y, V.mem (V.ordered x y) H →
        ∃ q U, InternalTree.Condition V.toSets .star Φ N q ∧ InternalTree.Refines V.toSets q p ∧
          InternalTree.Tree V.toSets .star Φ N q U r ∧
          (∀ s, V.mem s U → Node V.toSets .star N s h.val → V.mem x (V.app L s)) ∧
          (∀ s i w, V.mem s U → V.mem i a.val → V.atPair s i w →
            V.app w (V.app x i) = V.app y i) := by
  obtain ⟨B,ob⟩ := obstruction_rows std pr N T a.val h.val L
  obtain ⟨H,sub,ge,good⟩ := graph_many std sc tree nd large norm mass box ek ka ah sp pr labels ob
  refine ⟨H,sub,ge,?_⟩
  intro x y mxy
  obtain ⟨mx,my⟩ := split_member pr (sub _ mxy)
  obtain ⟨q,U,cq,qp,tq,dis⟩ := all_cuts_refine std sc tree nn (good _ mxy)
  have clear (s) (ms : V.mem s U) : ¬GraphFailure V N a.val h.val L V.empty x y s :=
    fun bad => dis _ ms ((ob _ _ _ _ V.laws.infinity.1.1 mx my).mpr
      ⟨refined_domain tree tq qp _ ms,bad⟩)
  exact ⟨q,U,cq,qp,tq,
    fun _ ms ns => Classical.byContradiction fun no => clear _ ms (.inl ⟨ns,no⟩),
    fun i j w ms mj sw => Classical.byContradiction fun no => clear _ ms (.inr
      ⟨j,w,mj,fun _ m => (V.laws.empty_spec _ m).elim,sw,no⟩)⟩

end
end IU11121.Spectra.FreshRows
